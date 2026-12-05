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

public import Papers.arxiv_2112_02327.CocompactStep1

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Papers.arxiv_2112_02327.CocompactCutoff
import TauCeti.Analysis.BoundedVariation.Compactness

/-!
# Cocompact Embeddings of $\dot{BV}(\mathbb{R}^N)$ and $\dot{W}^{1,1}(\mathbb{R}^N)$

This module formalizes Step 2 of Theorem 2.1, Remark 2.2, and Theorem 2.3 of Lin Zhao,
*Cocompact imbedding theorem for functions of bounded variation into Lorentz spaces*
(`arXiv:2112.02327v1`, `BV.tex`, lines 187–231).

## Main declarations

* `Papers.arxiv_2112_02327.dotBV_cocompact_of_le_oneStar`: cocompactness of
  $\dot{BV}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$ for $N \ge 2$ and
  $1 < q \le 1^\ast$ (`BV.tex`, Theorem 2.1).
* `Papers.arxiv_2112_02327.dotBV_cocompact`: cocompactness of
  $\dot{BV}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$ for all $N \ge 2$ and
  $1 < q \le \infty$ (`BV.tex`, Remark 2.2).
* `Papers.arxiv_2112_02327.d1p0ScaleShift`, `Papers.arxiv_2112_02327.IsD1p0ScaleShiftVanishing`,
  `Papers.arxiv_2112_02327.IsD1p0ScaleShiftCocompact`, and
  `Papers.arxiv_2112_02327.d1p0_cocompact`: cocompactness of the homogeneous Sobolev embedding
  $\dot{W}^{1,1}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$ (`TauCeti.D1p0`)
  for all $N \ge 2$ and $1 < q \le \infty$ (`BV.tex`, Theorem 2.3).

## Source correspondence

* `BV.tex`, Theorem 2.1 (Step 2) ↔ `dotBV_cocompact_of_le_oneStar`
* `BV.tex`, Remark 2.2 ↔ `dotBV_cocompact`
* `BV.tex`, Theorem 2.3 ↔ `d1p0ScaleShift`, `IsD1p0ScaleShiftVanishing`,
  `IsD1p0ScaleShiftCocompact`, `d1p0_cocompact`
-/

public noncomputable section

namespace Papers.arxiv_2112_02327

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti BoundedVariation TestFunction
open scoped ENNReal NNReal Topology Distributions RealInnerProductSpace

section MainTheorems

private def dyadicAnnulus (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    Option ℤ → Set (EuclideanSpace ℝ (Fin N))
  | none => {x | f x = 0}
  | some j => {x | (2 : ℝ) ^ (((N : ℤ) - 1) * j) ≤ |f x| ∧
      |f x| < (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 1))}

private lemma measurableSet_dyadicAnnulus (N : ℕ) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Measurable f) (idx : Option ℤ) : MeasurableSet (dyadicAnnulus N f idx) := by
  cases idx with
  | none => exact measurableSet_eq_fun hf measurable_const
  | some j =>
    exact (measurableSet_le measurable_const hf.norm).inter
      (measurableSet_lt hf.norm measurable_const)

private lemma pairwise_disjoint_dyadicAnnulus {N : ℕ} (hN : 2 ≤ N)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    Pairwise fun idx₁ idx₂ ↦ Disjoint (dyadicAnnulus N f idx₁) (dyadicAnnulus N f idx₂) := by
  intro idx₁ idx₂ hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  cases idx₁ with
  | none =>
    cases idx₂ with
    | none => exact hne rfl
    | some j =>
      simp only [dyadicAnnulus, mem_ofPred_eq] at hx1 hx2
      rw [hx1, abs_zero] at hx2
      exact not_lt_of_ge hx2.1 (zpow_pos two_pos _)
  | some j₁ =>
    cases idx₂ with
    | none =>
      simp only [dyadicAnnulus, mem_ofPred_eq] at hx1 hx2
      rw [hx2, abs_zero] at hx1
      exact not_lt_of_ge hx1.1 (zpow_pos two_pos _)
    | some j₂ =>
      have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg some h)
      simp only [dyadicAnnulus, mem_ofPred_eq] at hx1 hx2
      have hstep : ∀ a b : ℤ, a < b →
          (2 : ℝ) ^ (((N : ℤ) - 1) * (a + 1)) ≤ (2 : ℝ) ^ (((N : ℤ) - 1) * b) := by
        intro a b hab
        exact zpow_le_zpow_right₀ one_le_two
          (mul_le_mul_of_nonneg_left (by omega) (by omega))
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact not_lt_of_ge (hstep j₁ j₂ hlt) (hx2.1.trans_lt hx1.2)
      · exact not_lt_of_ge (hstep j₂ j₁ hgt) (hx1.1.trans_lt hx2.2)

private lemma iUnion_dyadicAnnulus {N : ℕ} (hN : 2 ≤ N)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    (⋃ idx : Option ℤ, dyadicAnnulus N f idx) = univ := by
  ext x
  simp only [mem_univ, iff_true, mem_iUnion]
  by_cases hx : f x = 0
  · exact ⟨none, hx⟩
  · have habs : 0 < |f x| := abs_pos.2 hx
    set d : ℤ := (N : ℤ) - 1
    have hd : 0 < d := by omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set L : ℝ := Real.log |f x| / Real.log 2
    set j : ℤ := ⌊L⌋ / d
    refine ⟨some j, ?_, ?_⟩
    · have hj1 : (j * d : ℝ) ≤ L := by
        have h1 : (j * d : ℝ) ≤ (⌊L⌋ : ℝ) := by
          exact_mod_cast Int.ediv_mul_le _ hd.ne'
        exact h1.trans (Int.floor_le _)
      have hexp1 : Real.log 2 * (((N : ℤ) - 1) * j : ℤ) ≤ Real.log |f x| := by
        calc Real.log 2 * (((N : ℤ) - 1) * j : ℤ) = Real.log 2 * (j * d : ℝ) := by
              dsimp [d]; push_cast; ring
          _ ≤ Real.log 2 * L := mul_le_mul_of_nonneg_left hj1 hlog2.le
          _ = Real.log |f x| := mul_div_cancel₀ _ hlog2.ne'
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, ← Real.exp_log habs]
      exact Real.exp_le_exp.2 hexp1
    · have hj2 : L < ((j + 1) * d : ℝ) := by
        have h3 : ⌊L⌋ + 1 ≤ (j + 1) * d := by
          have hlt : ⌊L⌋ < (j + 1) * d := (Int.ediv_lt_iff_lt_mul hd).1 (lt_add_one j)
          omega
        exact (Int.lt_floor_add_one L).trans_le (by exact_mod_cast h3)
      have hexp2 : Real.log |f x| < Real.log 2 * (((N : ℤ) - 1) * (j + 1) : ℤ) := by
        calc Real.log |f x| = Real.log 2 * L := (mul_div_cancel₀ _ hlog2.ne').symm
          _ < Real.log 2 * ((j + 1) * d : ℝ) := mul_lt_mul_of_pos_left hj2 hlog2
          _ = Real.log 2 * (((N : ℤ) - 1) * (j + 1) : ℤ) := by dsimp [d]; push_cast; ring
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, ← Real.exp_log habs]
      exact Real.exp_lt_exp.2 hexp2

private lemma isScaleShiftVanishing_subseq {N : ℕ} [NeZero N]
    {u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    (hu : IsScaleShiftVanishing N u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsScaleShiftVanishing N (u ∘ φ) := by
  classical
  rw [isScaleShiftVanishing_iff]
  intro j y
  let J : ℕ → ℤ := fun k ↦
    if hk : ∃ m : ℕ, φ m = k then j (Classical.choose hk) else 0
  let Y : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦
    if hk : ∃ m : ℕ, φ m = k then y (Classical.choose hk) else 0
  have hJ : ∀ m : ℕ, J (φ m) = j m := fun m ↦ by
    have hex : ∃ m' : ℕ, φ m' = φ m := ⟨m, rfl⟩
    simp only [J, dite_eq_left hex]
    rw [hφ.injective (Classical.choose_spec hex)]
  have hY : ∀ m : ℕ, Y (φ m) = y m := fun m ↦ by
    have hex : ∃ m' : ℕ, φ m' = φ m := ⟨m, rfl⟩
    simp only [Y, dite_eq_left hex]
    rw [hφ.injective (Classical.choose_spec hex)]
  have hw := ((isScaleShiftVanishing_iff N u).1 hu J Y).comp hφ.tendsto_atTop
  change DotBV.TendstoWeak atTop (fun m : ℕ ↦ DotBV.scaleShift (J (φ m)) (Y (φ m)) (u (φ m))) 0
    at hw
  have hcongr : (fun m : ℕ ↦ DotBV.scaleShift (J (φ m)) (Y (φ m)) (u (φ m))) =
      fun m : ℕ ↦ DotBV.scaleShift (j m) (y m) ((u ∘ φ) m) := by
    ext m; simp [Function.comp_apply, hJ m, hY m]
  rwa [hcongr] at hw

/-- **Theorem 2.1 (`BV.tex`, lines 147 & 187–230).** For $N \ge 2$ and
$1 < q \le 1^\ast = \frac{N}{N-1}$, the embedding
$\dot{BV}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$ is cocompact with respect to
the scaling-translation group $\mathcal{D}$. -/
theorem dotBV_cocompact_of_le_oneStar {N : ℕ} [NeZero N] (hN : 2 ≤ N) {q : ℝ≥0∞}
    (hq1 : 1 < q) (hqstar : q ≤ dotBVSobolevExp N) :
    IsScaleShiftCocompact N q := by
  classical
  rw [isScaleShiftCocompact_iff]
  intro u hu
  by_contra hnot
  have hp₁0 : dotBVSobolevExp N ≠ 0 := dotBVSobolevExp_ne_zero hN
  have hp₁top : dotBVSobolevExp N ≠ (∞ : ℝ≥0∞) := dotBVSobolevExp_ne_top N
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hqtop : q ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top hp₁top hqstar
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hq_gt1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq1
  have hq_sub1 : 0 < q.toReal - 1 := sub_pos.2 hq_gt1
  rw [ENNReal.tendsto_nhds_zero] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq₀⟩ := hnot
  set ε : ℝ≥0∞ := min ε₀ 1
  have hε_pos : 0 < ε := lt_min hε₀ zero_lt_one
  have hε_top : ε ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hfreq : ∃ᶠ k : ℕ in atTop,
      ε < eLorentzNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume :=
    hfreq₀.mono fun _ hk ↦ (min_le_left _ _).trans_lt hk
  obtain ⟨φ, hφ_mono, hφ_gt⟩ := extraction_of_frequently_atTop hfreq
  set u' : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) := u ∘ φ
  have hu' : IsScaleShiftVanishing N u' := isScaleShiftVanishing_subseq hu hφ_mono
  obtain ⟨C_bv, hC_bv⟩ := hu'.bddAbove_norm
  set B_bv : ℝ := max C_bv 0
  have hB_bv : ∀ m : ℕ, ‖u' m‖ ≤ B_bv := fun m ↦ (hC_bv ⟨m, rfl⟩).trans (le_max_left _ _)
  obtain ⟨L, hL⟩ := exists_lipschitzWith_cutoffBase N
  let f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m ↦
    (u' m).locallyIntegrable.aestronglyMeasurable.mk (u' m)
  have hf_meas : ∀ m : ℕ, Measurable (f m) := fun m ↦
    (u' m).locallyIntegrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_ae : ∀ m : ℕ, f m =ᵐ[volume] (u' m : EuclideanSpace ℝ (Fin N) → ℝ) := fun m ↦
    (u' m).locallyIntegrable.aestronglyMeasurable.ae_eq_mk.symm
  have hf_mem : ∀ m : ℕ, MemDotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) (f m) :=
    fun m ↦ (u' m).memDotBV.congr_ae (hf_ae m).symm
  set C_sob := dotBVSobolevSharpConst (volume : Measure (EuclideanSpace ℝ (Fin N)))
  have hC_sob_top : C_sob < (∞ : ℝ≥0∞) := dotBVSobolevSharpConst_lt_top _
  set K_bnd : ℝ≥0∞ := C_sob * (4 * (L : ℝ≥0∞) * ENNReal.ofReal B_bv)
  have hK_bnd_top : K_bnd < (∞ : ℝ≥0∞) :=
    ENNReal.mul_lt_top hC_sob_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top) ENNReal.ofReal_lt_top)
  let supPiece : ℕ → ℝ≥0∞ := fun m ↦
    ⨆ j : ℤ, eLorentzNorm (cutoffDyadic N j ∘ f m) (dotBVSobolevExp N) q volume
  have hpiece_le : ∀ m j,
      eLorentzNorm (cutoffDyadic N j ∘ f m) (dotBVSobolevExp N) q volume ≤
        C_sob * ((L : ℝ≥0∞) * ENNReal.ofReal B_bv) := by
    intro m j
    have hcomp := lipschitz_comp_memDotBV (lipschitzWith_cutoffDyadic hL j)
      (cutoffDyadic_zero N j) (hf_mem m)
    have hemb := (dotBV_lorentz_embedding hN hq1.le (DotBV.ofFunction _ hcomp.1)).1
    rw [eLorentzNorm_congr_ae (DotBV.coeFn_ofFunction _ hcomp.1) _ _] at hemb
    have htv_f : totalVariationOn volume ⊤ (f m) = ENNReal.ofReal ‖u' m‖ := by
      rw [totalVariationOn_congr_ae (by simpa using hf_ae m), ← DotBV.ofReal_norm (u' m)]
    refine hemb.trans ?_
    rw [← ofReal_norm, DotBV.norm_def, DotBV.totalVariationOn_ofFunction,
      ENNReal.ofReal_toReal (hcomp.2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (by rw [htv_f]; exact ENNReal.ofReal_lt_top))).ne]
    calc C_sob * totalVariationOn volume ⊤ (cutoffDyadic N j ∘ f m)
        ≤ C_sob * ((L : ℝ≥0∞) * totalVariationOn volume ⊤ (f m)) :=
          mul_le_mul_right hcomp.2 _
      _ ≤ C_sob * ((L : ℝ≥0∞) * ENNReal.ofReal B_bv) := by
          rw [htv_f]
          gcongr
          exact hB_bv m
  have hsup_top : ∀ m : ℕ, supPiece m < (∞ : ℝ≥0∞) := fun m ↦
    (iSup_le (hpiece_le m)).trans_lt (ENNReal.mul_lt_top hC_sob_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))
  have hrpow_bound : ∀ m : ℕ,
      eLorentzNorm (u' m : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume ^ q.toReal ≤
        K_bnd * supPiece m ^ (q.toReal - 1) := by
    intro m
    rw [← eLorentzNorm_congr_ae (hf_ae m)]
    have hqp : q.toReal ≤ (dotBVSobolevExp N).toReal := ENNReal.toReal_mono hp₁top hqstar
    have hcompl : volume (⋃ idx : Option ℤ, dyadicAnnulus N (f m) idx)ᶜ = 0 := by
      rw [iUnion_dyadicAnnulus hN (f m), compl_univ, measure_empty]
    have hpart := eLorentzNorm_rpow_le_tsum_restrict (f m) (volume : Measure _)
      (measurableSet_dyadicAnnulus N (hf_meas m)) (pairwise_disjoint_dyadicAnnulus hN (f m))
      hcompl hq_pos hqp
    rw [ENNReal.ofReal_toReal hp₁top, ENNReal.ofReal_toReal hqtop] at hpart
    have hnone_zero :
        eLorentzNorm (f m) (dotBVSobolevExp N) q
          (volume.restrict (dyadicAnnulus N (f m) none)) ^ q.toReal = 0 := by
      have hae0 : f m =ᵐ[volume.restrict (dyadicAnnulus N (f m) none)]
          (0 : EuclideanSpace ℝ (Fin N) → ℝ) := by
        filter_upwards [ae_restrict_mem (measurableSet_dyadicAnnulus N (hf_meas m) none)] with x hx
        exact hx
      rw [eLorentzNorm_congr_ae hae0, eLorentzNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
    have hopt_sum :
        (∑' i : Option ℤ,
          eLorentzNorm (f m) (dotBVSobolevExp N) q
            (volume.restrict (dyadicAnnulus N (f m) i)) ^ q.toReal) =
          eLorentzNorm (f m) (dotBVSobolevExp N) q
            (volume.restrict (dyadicAnnulus N (f m) none)) ^ q.toReal +
          ∑' j : ℤ,
            eLorentzNorm (f m) (dotBVSobolevExp N) q
              (volume.restrict (dyadicAnnulus N (f m) (some j))) ^ q.toReal := by
      set g : Option ℤ → ℝ≥0∞ := fun i ↦
        eLorentzNorm (f m) (dotBVSobolevExp N) q
          (volume.restrict (dyadicAnnulus N (f m) i)) ^ q.toReal
      refine le_antisymm ?_ ?_
      · rw [tsum_eq_iSup_sum]
        refine iSup_le fun S ↦ ?_
        let T : Finset ℤ := S.biUnion fun i ↦ match i with | none => ∅ | some j => {j}
        have hsub : S ⊆ insert none (T.image some) := by
          intro i hi
          cases i with
          | none => exact Finset.mem_insert_self none _
          | some j =>
            refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, ?_, rfl⟩)
            exact Finset.mem_biUnion.2 ⟨some j, hi, Finset.mem_singleton_self j⟩
        calc ∑ i ∈ S, g i
            ≤ ∑ i ∈ insert none (T.image some), g i := Finset.sum_le_sum_of_subset hsub
          _ = g none + ∑ j ∈ T, g (some j) := by
              rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
          _ ≤ g none + ∑' j : ℤ, g (some j) :=
              add_le_add_right (sum_le_tsum T) _
      · rw [tsum_eq_iSup_sum, ENNReal.add_iSup]
        refine iSup_le fun T ↦ ?_
        calc g none + ∑ j ∈ T, g (some j)
            = ∑ i ∈ insert none (T.image some), g i := by
              rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
          _ ≤ ∑' i : Option ℤ, g i := sum_le_tsum _
    rw [hopt_sum, hnone_zero, zero_add] at hpart
    refine hpart.trans ?_
    have heach : ∀ j : ℤ,
        eLorentzNorm (f m) (dotBVSobolevExp N) q
          (volume.restrict (dyadicAnnulus N (f m) (some j))) ^ q.toReal ≤
          (C_sob * totalVariationOn volume ⊤ (cutoffDyadic N j ∘ f m)) *
            supPiece m ^ (q.toReal - 1) := by
      intro j
      have hae_j : (fun x ↦ ‖f m x‖ₑ) =ᵐ[volume.restrict (dyadicAnnulus N (f m) (some j))]
          fun x ↦ ‖(cutoffDyadic N j ∘ f m) x‖ₑ := by
        filter_upwards [ae_restrict_mem (measurableSet_dyadicAnnulus N (hf_meas m) (some j))]
          with x hx
        simp only [dyadicAnnulus, mem_ofPred_eq] at hx
        rw [Function.comp_apply, cutoffDyadic_eq_abs_of_mem hN j hx.1 hx.2,
          Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
      have hnorm_j :
          eLorentzNorm (f m) (dotBVSobolevExp N) q
            (volume.restrict (dyadicAnnulus N (f m) (some j))) ≤
            eLorentzNorm (cutoffDyadic N j ∘ f m) (dotBVSobolevExp N) q volume := by
        have hrearr : ∀ s,
            (volume.restrict (dyadicAnnulus N (f m) (some j))).decreasingRearrangement
              (fun x ↦ ‖f m x‖ₑ) s =
            (volume.restrict (dyadicAnnulus N (f m) (some j))).decreasingRearrangement
              (fun x ↦ ‖(cutoffDyadic N j ∘ f m) x‖ₑ) s := fun s ↦ by
          rw [decreasingRearrangement_eq_sSup, decreasingRearrangement_eq_sSup]
          congr 1; ext lam
          refine and_congr_right fun _ ↦ ?_
          rw [measure_congr (μ := volume.restrict (dyadicAnnulus N (f m) (some j))) ?_]
          filter_upwards [hae_j] with x hx
          simp only [hx]
        have hequi :
            eLorentzNorm (f m) (dotBVSobolevExp N) q
              (volume.restrict (dyadicAnnulus N (f m) (some j))) =
              eLorentzNorm (cutoffDyadic N j ∘ f m) (dotBVSobolevExp N) q
                (volume.restrict (dyadicAnnulus N (f m) (some j))) := by
          simp only [eLorentzNorm_def, hrearr]
        rw [hequi]
        exact eLorentzNorm_restrict_le _ _ _ _ _
      have htv_f : totalVariationOn volume ⊤ (f m) = ENNReal.ofReal ‖u' m‖ := by
        rw [totalVariationOn_congr_ae (by simpa using hf_ae m), ← DotBV.ofReal_norm (u' m)]
      have hcomp := lipschitz_comp_memDotBV (lipschitzWith_cutoffDyadic hL j)
        (cutoffDyadic_zero N j) (hf_mem m)
      have hemb := (dotBV_lorentz_embedding hN hq1.le (DotBV.ofFunction _ hcomp.1)).1
      rw [eLorentzNorm_congr_ae (DotBV.coeFn_ofFunction _ hcomp.1) _ _,
        ← ofReal_norm, DotBV.norm_def, DotBV.totalVariationOn_ofFunction,
        ENNReal.ofReal_toReal (hcomp.2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
          (by rw [htv_f]; exact ENNReal.ofReal_lt_top))).ne] at hemb
      calc eLorentzNorm (f m) (dotBVSobolevExp N) q
              (volume.restrict (dyadicAnnulus N (f m) (some j))) ^ q.toReal
          ≤ eLorentzNorm (cutoffDyadic N j ∘ f m) (dotBVSobolevExp N) q volume ^ q.toReal :=
            ENNReal.rpow_le_rpow hnorm_j hq_pos.le
        _ = eLorentzNorm (cutoffDyadic N j ∘ f m) (dotBVSobolevExp N) q volume ^ (1 : ℝ) *
              eLorentzNorm (cutoffDyadic N j ∘ f m) (dotBVSobolevExp N) q volume ^
                (q.toReal - 1) := by
            rw [← ENNReal.rpow_add_of_nonneg (y := (1 : ℝ)) (z := q.toReal - 1)
              zero_le_one hq_sub1.le, add_sub_cancel]
        _ ≤ (C_sob * totalVariationOn volume ⊤ (cutoffDyadic N j ∘ f m)) *
              supPiece m ^ (q.toReal - 1) := by
            rw [ENNReal.rpow_one]
            exact mul_le_mul' hemb (ENNReal.rpow_le_rpow
              (le_iSup (fun k : ℤ ↦ eLorentzNorm (cutoffDyadic N k ∘ f m)
                (dotBVSobolevExp N) q volume) j) hq_sub1.le)
    have htv_f : totalVariationOn volume ⊤ (f m) = ENNReal.ofReal ‖u' m‖ := by
      rw [totalVariationOn_congr_ae (by simpa using hf_ae m), ← DotBV.ofReal_norm (u' m)]
    calc ∑' j : ℤ,
          eLorentzNorm (f m) (dotBVSobolevExp N) q
            (volume.restrict (dyadicAnnulus N (f m) (some j))) ^ q.toReal
        ≤ ∑' j : ℤ,
            (C_sob * totalVariationOn volume ⊤ (cutoffDyadic N j ∘ f m)) *
              supPiece m ^ (q.toReal - 1) := tsum_le_tsum heach
      _ = C_sob * (∑' j : ℤ, totalVariationOn volume ⊤ (cutoffDyadic N j ∘ f m)) *
            supPiece m ^ (q.toReal - 1) := by
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      _ ≤ C_sob * (4 * (L : ℝ≥0∞) * ENNReal.ofReal B_bv) * supPiece m ^ (q.toReal - 1) := by
          have h4 := tsum_totalVariationOn_cutoffDyadic_le hN hL (memDotBV_iff.1 (hf_mem m)).1
          rw [htv_f] at h4
          have h4' : ∑' j : ℤ, totalVariationOn volume ⊤ (cutoffDyadic N j ∘ f m) ≤
              4 * (L : ℝ≥0∞) * ENNReal.ofReal B_bv :=
            h4.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hB_bv m)) _)
          exact mul_le_mul_left (mul_le_mul_right h4' _) _
  have hK_pos : 0 < K_bnd := by
    by_contra hK0
    rw [not_lt, nonpos_iff_eq_zero] at hK0
    have h0 := hrpow_bound 0
    rw [hK0, zero_mul, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at h0
    rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hgt0 : ε < eLorentzNorm (u' 0 : EuclideanSpace ℝ (Fin N) → ℝ)
          (dotBVSobolevExp N) q volume := hφ_gt 0
      rw [h1] at hgt0
      exact (not_lt_of_ge zero_le) hgt0
    · exact (not_lt_of_gt hq_pos) h2
  set δ : ℝ≥0∞ := ((ε ^ q.toReal / K_bnd) ^ (q.toReal - 1)⁻¹) / 2
  have hδ_pos : 0 < δ := by
    refine ENNReal.div_pos ?_ (by simp)
    refine (ENNReal.rpow_pos ?_ ?_).ne'
    · exact ENNReal.div_pos_iff.2 ⟨(ENNReal.rpow_pos hε_pos hε_top).ne', hK_bnd_top.ne⟩
    · exact ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg hq_pos.le hε_top) hK_pos.ne'
  have hex_j : ∀ m : ℕ, ∃ j : ℤ,
      δ < eLorentzNorm (cutoffDyadic N j ∘ f m) (dotBVSobolevExp N) q volume := by
    intro m
    rw [← lt_iSup_iff]
    have hlow : ε ^ q.toReal ≤ K_bnd * supPiece m ^ (q.toReal - 1) :=
      (ENNReal.rpow_le_rpow (hφ_gt m).le hq_pos.le).trans (hrpow_bound m)
    have hdiv : ε ^ q.toReal / K_bnd ≤ supPiece m ^ (q.toReal - 1) :=
      ENNReal.div_le_of_le_mul
        (hlow.trans_eq (mul_comm (K_bnd : ℝ≥0∞) (supPiece m ^ (q.toReal - 1))))
    have hrpow_inv : (ε ^ q.toReal / K_bnd) ^ (q.toReal - 1)⁻¹ ≤ supPiece m := by
      calc (ε ^ q.toReal / K_bnd) ^ (q.toReal - 1)⁻¹
          ≤ (supPiece m ^ (q.toReal - 1)) ^ (q.toReal - 1)⁻¹ :=
            ENNReal.rpow_le_rpow hdiv (inv_nonneg.2 hq_sub1.le)
        _ = supPiece m := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq_sub1.ne', ENNReal.rpow_one]
    have hbase0 : (ε ^ q.toReal / K_bnd) ^ (q.toReal - 1)⁻¹ ≠ 0 := by
      intro h0
      simp [δ, h0] at hδ_pos
    have hbasetop : (ε ^ q.toReal / K_bnd) ^ (q.toReal - 1)⁻¹ ≠ (∞ : ℝ≥0∞) :=
      (hrpow_inv.trans_lt (hsup_top m)).ne
    exact (ENNReal.half_lt_self hbase0 hbasetop).trans_le hrpow_inv
  choose j hj using hex_j
  let w : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) := fun m ↦
    DotBV.ofFunction (cutoffDyadic N (j m) ∘ f m)
      (lipschitz_comp_memDotBV (lipschitzWith_cutoffDyadic hL (j m))
        (cutoffDyadic_zero N (j m)) (hf_mem m)).1
  let v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) := fun m ↦
    DotBV.scaleShift (-j m) 0 (w m)
  have hg_meas_all : ∀ m : ℕ, Measurable (dotBVScaleShiftFun N (-j m) 0 (f m)) := by
    intro m
    have heq : dotBVScaleShiftFun N (-j m) 0 (f m) = fun x ↦
        (2 : ℝ) ^ (((N : ℤ) - 1) * (-j m)) * f m ((2 : ℝ) ^ (-j m) • (x - 0)) :=
      funext fun _ ↦ dotBVScaleShiftFun_apply _ _ _ _ _
    rw [heq]
    exact measurable_const.mul
      ((hf_meas m).comp ((measurable_const_smul _).comp (measurable_sub_const _)))
  have hv_ae : ∀ m : ℕ,
      (v m : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
        fun x ↦ cutoffBase N (|dotBVScaleShiftFun N (-j m) 0 (f m) x|) := by
    intro m
    refine (DotBV.scaleShift_apply_ae (-j m) 0 (w m)).trans ?_
    refine (dotBVScaleShiftFun_congr_ae (-j m) 0 (DotBV.coeFn_ofFunction _ _)).trans ?_
    filter_upwards with x
    rw [finrank_euclideanSpace_fin, dotBVScaleShiftFun_neg_cutoffDyadic]
  have hv_LInf : ∀ m : ℕ,
      eLpNorm (v m : EuclideanSpace ℝ (Fin N) → ℝ) ∞ volume ≤ ENNReal.ofReal (cutoffOuter N) := by
    intro m
    rw [eLpNorm_congr_ae (hv_ae m), eLpNorm_exponent_top]
    · refine essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (cutoffBase_nonneg N _)]
      exact ENNReal.ofReal_le_ofReal (cutoffBase_le_cutoffOuter hN _)
    · exact (hL.continuous.measurable.comp (hg_meas_all m).norm).aestronglyMeasurable
  set C_exp := ENNReal.ofReal
    ((q.toReal / (dotBVSobolevExp N).toReal) ^ ((q⁻¹).toReal - ((∞ : ℝ≥0∞)⁻¹).toReal))
  set M_vol : ℝ≥0∞ :=
    ((C_exp * (C_sob * ENNReal.ofReal B_bv)) / ENNReal.ofReal (cutoffInner N)) ^
      (dotBVSobolevExp N).toReal
  have hM_vol_top : M_vol < (∞ : ℝ≥0∞) := by
    refine ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ?_
    exact ENNReal.div_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top hC_sob_top.ne ENNReal.ofReal_ne_top))
      (ENNReal.ofReal_pos.2 (cutoffInner_pos N)).ne'
  have hv_L1 : ∀ m : ℕ,
      eLpNorm (v m : EuclideanSpace ℝ (Fin N) → ℝ) 1 volume ≤
        ENNReal.ofReal (cutoffOuter N) * M_vol := by
    intro m
    rw [eLpNorm_congr_ae (hv_ae m)]
    let g_m : EuclideanSpace ℝ (Fin N) → ℝ := dotBVScaleShiftFun N (-j m) 0 (f m)
    let E_m : Set (EuclideanSpace ℝ (Fin N)) := {x | cutoffInner N < |g_m x|}
    have hg_meas : Measurable g_m := hg_meas_all m
    have hvol_Em : volume E_m ≤ M_vol := by
      have hweak : ENNReal.ofReal (cutoffInner N) * volume E_m ^ ((dotBVSobolevExp N)⁻¹).toReal ≤
          eLorentzNorm g_m (dotBVSobolevExp N) ∞ volume := by
        have hset_eq : E_m = {x | ENNReal.ofReal (cutoffInner N) < ‖g_m x‖ₑ} := by
          ext x
          simp only [E_m, mem_ofPred_eq, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg (cutoffInner_pos N).le]
        rw [hset_eq, eLorentzNorm_top_right_eq_iSup_meas_lt g_m hp₁0 hp₁top volume]
        exact le_iSup₂_of_le (cutoffInner N) (cutoffInner_pos N) le_rfl
      have hlor_inf : eLorentzNorm g_m (dotBVSobolevExp N) ∞ volume ≤
          C_exp * (C_sob * ENNReal.ofReal B_bv) := by
        calc eLorentzNorm g_m (dotBVSobolevExp N) ∞ volume
            ≤ C_exp * eLorentzNorm g_m (dotBVSobolevExp N) q volume :=
              eLorentzNorm_le_of_exponent_le g_m hp₁0 hp₁top hq0 le_top volume
          _ = C_exp * eLorentzNorm (f m) (dotBVSobolevExp N) q volume := by
              congr 1
              have hsc := (scaleShift_isometry_dotBV_and_lorentz hN (-j m) 0 q
                (DotBV.ofFunction (f m) (hf_mem m))).2
              rw [eLorentzNorm_congr_ae
                  ((DotBV.scaleShift_apply_ae (-j m) 0 _).trans
                    (dotBVScaleShiftFun_congr_ae (-j m) 0 (DotBV.coeFn_ofFunction _ _))) _ _,
                eLorentzNorm_congr_ae (DotBV.coeFn_ofFunction _ _) _ _,
                finrank_euclideanSpace_fin] at hsc
              exact hsc
          _ ≤ C_exp * (C_sob * ENNReal.ofReal B_bv) := by
              rw [eLorentzNorm_congr_ae (hf_ae m)]
              refine mul_le_mul_right ((dotBV_lorentz_embedding hN hq1.le (u' m)).1.trans ?_) _
              rw [← ofReal_norm]
              exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hB_bv m)) _
      have hpow_le : volume E_m ^ ((dotBVSobolevExp N)⁻¹).toReal ≤
          (C_exp * (C_sob * ENNReal.ofReal B_bv)) / ENNReal.ofReal (cutoffInner N) :=
        ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (cutoffInner_pos N)).ne')
          (Or.inl ENNReal.ofReal_ne_top) |>.2 (by rw [mul_comm]; exact hweak.trans hlor_inf)
      calc volume E_m =
            (volume E_m ^ ((dotBVSobolevExp N)⁻¹).toReal) ^ (dotBVSobolevExp N).toReal := by
            rw [← ENNReal.rpow_mul, ENNReal.toReal_inv,
              inv_mul_cancel₀ (ENNReal.toReal_pos hp₁0 hp₁top).ne', ENNReal.rpow_one]
        _ ≤ M_vol := ENNReal.rpow_le_rpow hpow_le ENNReal.toReal_nonneg
    have hpt_le : ∀ x : EuclideanSpace ℝ (Fin N),
        ‖cutoffBase N (|g_m x|)‖ₑ ≤ E_m.indicator (fun _ ↦ ENNReal.ofReal (cutoffOuter N)) x := by
      intro x
      by_cases hx : x ∈ E_m
      · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (cutoffBase_nonneg N _)]
        exact ENNReal.ofReal_le_ofReal (cutoffBase_le_cutoffOuter hN _)
      · rw [indicator_of_notMem hx]
        have hnot : |g_m x| ∉ Ioo (cutoffInner N) (cutoffOuter N) := fun h ↦ hx h.1
        rw [cutoffBase_eq_zero_of_notMem_Ioo hN hnot, eNorm_zero]
    change eLpNorm (cutoffBase N ∘ fun x ↦ ‖g_m x‖) 1 volume ≤
      ENNReal.ofReal (cutoffOuter N) * M_vol
    rw [eLpNorm_one_eq_lintegral_eNorm
      (hL.continuous.measurable.comp hg_meas.norm).aestronglyMeasurable]
    calc ∫⁻ x, ‖cutoffBase N (|g_m x|)‖ₑ ∂volume
        ≤ ∫⁻ x, E_m.indicator (fun _ ↦ ENNReal.ofReal (cutoffOuter N)) x ∂volume :=
          lintegral_mono hpt_le
      _ = ENNReal.ofReal (cutoffOuter N) * volume E_m :=
          lintegral_indicator_const (measurableSet_lt measurable_const hg_meas.norm) _
      _ ≤ ENNReal.ofReal (cutoffOuter N) * M_vol := mul_le_mul_right hvol_Em _
  have hv_van : IsScaleShiftVanishing N v := by
    rw [isScaleShiftVanishing_iff]
    intro J Y
    refine DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd (fun K hK ↦ ?_) ?_
    · have hw_lim :=
        ((isScaleShiftVanishing_iff N u').1 hu' (fun m ↦ J m + -j m) Y).tendsto_setLIntegral K hK
      have hmul := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) hw_lim (.inr ENNReal.coe_ne_top)
      rw [mul_zero] at hmul
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ zero_le) fun m ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_ae ?_)
      filter_upwards [DotBV.coeFn_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))),
        DotBV.scaleShift_apply_ae (J m) (Y m) (v m),
        dotBVScaleShiftFun_congr_ae (J m) (Y m) (hv_ae m),
        DotBV.scaleShift_apply_ae (J m + -j m) (Y m) (u' m),
        dotBVScaleShiftFun_congr_ae (J m + -j m) (Y m) (hf_ae m)] with x hx0 h1 h2 h3 h4
      rw [hx0, Pi.zero_apply, sub_zero, sub_zero, h1.trans h2, h3.trans h4.symm,
        finrank_euclideanSpace_fin]
      set z_m := dotBVScaleShiftFun N (-j m) 0 (f m) ((2 : ℝ) ^ (J m) • (x - Y m))
      have hbase_le : ‖cutoffBase N (|z_m|)‖ₑ ≤ (L : ℝ≥0∞) * ‖z_m‖ₑ := by
        calc ‖cutoffBase N (|z_m|)‖ₑ
            = edist (cutoffBase N (|z_m|)) (cutoffBase N 0) := by
                rw [cutoffBase_zero N, edist_zero_right]
          _ ≤ (L : ℝ≥0∞) * edist (|z_m|) 0 := hL.edist_le_mul _ 0
          _ = (L : ℝ≥0∞) * ‖z_m‖ₑ := by simp [edist_zero_right]
      have hlhs_eq :
          ‖dotBVScaleShiftFun N (J m) (Y m)
              (fun y ↦ cutoffBase N (|dotBVScaleShiftFun N (-j m) 0 (f m) y|)) x‖ₑ =
            ‖(2 : ℝ) ^ (((N : ℤ) - 1) * J m)‖ₑ * ‖cutoffBase N (|z_m|)‖ₑ := by
        rw [dotBVScaleShiftFun_apply, eNorm_mul]
      have hrhs_eq :
          ‖dotBVScaleShiftFun N (J m + -j m) (Y m) (f m) x‖ₑ =
            ‖(2 : ℝ) ^ (((N : ℤ) - 1) * J m)‖ₑ * ‖z_m‖ₑ := by
        have hcomp_eq : dotBVScaleShiftFun N (J m + -j m) (Y m) (f m) x =
            dotBVScaleShiftFun N (J m) (Y m) (dotBVScaleShiftFun N (-j m) 0 (f m)) x := by
          rw [dotBVScaleShiftFun_comp, smul_zero, add_zero]
        rw [hcomp_eq, dotBVScaleShiftFun_apply, eNorm_mul]
      rw [hlhs_eq, hrhs_eq]
      calc ‖(2 : ℝ) ^ (((N : ℤ) - 1) * J m)‖ₑ * ‖cutoffBase N (|z_m|)‖ₑ
          ≤ ‖(2 : ℝ) ^ (((N : ℤ) - 1) * J m)‖ₑ * ((L : ℝ≥0∞) * ‖z_m‖ₑ) :=
            mul_le_mul_right hbase_le _
        _ = (L : ℝ≥0∞) * (‖(2 : ℝ) ^ (((N : ℤ) - 1) * J m)‖ₑ * ‖z_m‖ₑ) := by ac_rfl
    · refine ⟨(L : ℝ) * B_bv, .of_forall fun m ↦ ?_⟩
      rw [(DotBV.scaleShift (J m) (Y m)).norm_map, (DotBV.scaleShift (-j m) 0).norm_map]
      have hcomp := lipschitz_comp_memDotBV (lipschitzWith_cutoffDyadic hL (j m))
        (cutoffDyadic_zero N (j m)) (hf_mem m)
      have htv_f : totalVariationOn volume ⊤ (f m) = ENNReal.ofReal ‖u' m‖ := by
        rw [totalVariationOn_congr_ae (by simpa using hf_ae m), ← DotBV.ofReal_norm (u' m)]
      rw [DotBV.norm_def, DotBV.totalVariationOn_ofFunction]
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg L.coe_nonneg (le_max_right _ _)) ?_
      rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      refine hcomp.2.trans ?_
      rw [htv_f]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hB_bv m)) _
  have hv_lim := cocompact_of_bdd_LInf_L1 hN hq1 hqstar hv_van
    (M := cutoffOuter N) (M₁ := (cutoffOuter N) * M_vol.toReal) hv_LInf fun m ↦ by
      refine (hv_L1 m).trans_eq ?_
      rw [ENNReal.ofReal_mul ((cutoffBase_nonneg N 0).trans (cutoffBase_le_cutoffOuter hN 0)),
        ENNReal.ofReal_toReal hM_vol_top.ne]
  have hv_lower : ∀ m : ℕ,
      δ ≤ eLorentzNorm (v m : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume := by
    intro m
    have hsc := (scaleShift_isometry_dotBV_and_lorentz hN (-j m) 0 q (w m)).2
    rw [hsc, eLorentzNorm_congr_ae (DotBV.coeFn_ofFunction _ _) _ _]
    exact (hj m).le
  exact (not_lt_of_ge
    (le_of_tendsto_of_tendsto tendsto_const_nhds hv_lim (.of_forall hv_lower))) hδ_pos

/-- **Remark 2.2 (`BV.tex`, line 148).** For $N \ge 2$ and all $1 < q \le \infty$, the embedding
$\dot{BV}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$ is cocompact with respect to
the scaling-translation group $\mathcal{D}$. -/
theorem dotBV_cocompact {N : ℕ} [NeZero N] (hN : 2 ≤ N) {q : ℝ≥0∞} (hq1 : 1 < q) :
    IsScaleShiftCocompact N q := by
  by_cases hqstar : q ≤ dotBVSobolevExp N
  · exact dotBV_cocompact_of_le_oneStar hN hq1 hqstar
  · push Not at hqstar
    rw [isScaleShiftCocompact_iff]
    intro u hu
    have hp₁0 : dotBVSobolevExp N ≠ 0 := dotBVSobolevExp_ne_zero hN
    have hp₁top : dotBVSobolevExp N ≠ (∞ : ℝ≥0∞) := dotBVSobolevExp_ne_top N
    have hlim0 := (isScaleShiftCocompact_iff N (dotBVSobolevExp N)).1
      (dotBV_cocompact_of_le_oneStar hN (one_lt_dotBVSobolevExp hN) le_rfl) u hu
    set C : ℝ≥0∞ := ENNReal.ofReal
      (((dotBVSobolevExp N).toReal / (dotBVSobolevExp N).toReal) ^
        (((dotBVSobolevExp N)⁻¹).toReal - (q⁻¹).toReal))
    have hmul := ENNReal.Tendsto.const_mul (a := C) hlim0 (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ zero_le) fun k ↦ ?_
    exact eLorentzNorm_le_of_exponent_le (u k : EuclideanSpace ℝ (Fin N) → ℝ)
      hp₁0 hp₁top hp₁0 hqstar.le volume

/-! ### Theorem 2.3: Cocompactness of $\dot{W}^{1,1}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}$ -/

/-- The homogeneous scaling-translation group action on $\dot{W}^{1,1}(\mathbb{R}^N)$
(`TauCeti.D1p0 volume ⊤ 1`), acting on representatives by
`u ↦ (x ↦ 2 ^ ((N - 1) * j) * u (2 ^ j • x - y))` (corresponding to
`DotBV.scaleShift j ((2 : ℝ) ^ (-j) • y)` under `D1p0.toDotBVₗᵢ`). -/
def d1p0ScaleShift (N : ℕ) (j : ℤ) (y : EuclideanSpace ℝ (Fin N)) :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1 ≃ₗᵢ[ℝ]
      D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1 :=
  (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin N))) (1 : ℝ≥0∞) (-y)).trans
    (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin N))) (1 : ℝ≥0∞)
      ((2 : ℝ) ^ (-j)) (zpow_pos two_pos _))

/-- A sequence `(u_k)` in $\dot{W}^{1,1}(\mathbb{R}^N)$ is **$\mathcal{D}$-vanishing** if
`d1p0ScaleShift N (j k) (y k) (u k) ⇀ 0` weakly in $\dot{W}^{1,1}(\mathbb{R}^N)$ for every
sequence `(j_k, y_k) ∈ ℤ × ℝ^N`. -/
def IsD1p0ScaleShiftVanishing (N : ℕ)
    (u : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1) : Prop :=
  ∀ (j : ℕ → ℤ) (y : ℕ → EuclideanSpace ℝ (Fin N))
    (φ : StrongDual ℝ (D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1)),
    Tendsto (fun k ↦ φ (d1p0ScaleShift N (j k) (y k) (u k))) atTop (𝓝 0)

/-- The embedding $\dot{W}^{1,1}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$
($N \ge 2$) is **cocompact** with respect to $\mathcal{D}$ if every $\mathcal{D}$-vanishing sequence
in $\dot{W}^{1,1}(\mathbb{R}^N)$ converges to `0` in $L^{1^\ast, q}(\mathbb{R}^N)$. -/
def IsD1p0ScaleShiftCocompact (N : ℕ) [NeZero N] (hN : 2 ≤ N) (q : ℝ≥0∞) : Prop :=
  ∀ u : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1,
    IsD1p0ScaleShiftVanishing N u →
      let hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
        simpa [finrank_euclideanSpace_fin] using hN
      Tendsto
        (fun k ↦ eLorentzNorm (D1p0.toDotBVₗᵢ hd (u k) : EuclideanSpace ℝ (Fin N) → ℝ)
          (dotBVSobolevExp N) q volume)
        atTop (𝓝 0)

private lemma toDotBVₗᵢ_d1p0ScaleShift {N : ℕ} [NeZero N]
    (hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) (j : ℤ)
    (y : EuclideanSpace ℝ (Fin N))
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1) :
    D1p0.toDotBVₗᵢ hd (d1p0ScaleShift N j y u) =
      DotBV.scaleShift j ((2 : ℝ) ^ (-j) • y) (D1p0.toDotBVₗᵢ hd u) := by
  dsimp [d1p0ScaleShift]
  rw [D1p0.toDotBVₗᵢ_dilate_zpow hd j, D1p0.toDotBVₗᵢ_translate hd (-y), neg_neg,
    DotBV.scaleShift_comp, add_zero, zero_add]

private lemma exists_norm_le_of_tendsto_zero_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℕ → StrongDual ℝ E →L[ℝ] ℝ}
    (hlim : ∀ φ : StrongDual ℝ E, Tendsto (fun k ↦ f k φ) atTop (𝓝 0))
    (φ : StrongDual ℝ E) : ∃ C : ℝ, ∀ k : ℕ, ‖f k φ‖ ≤ C := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (hlim φ) 1 zero_lt_one)
  let s : Finset ℝ := (Finset.range (K + 1)).image fun k ↦ ‖f k φ‖
  have hs : s.Nonempty := ⟨‖f 0 φ‖, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩
  refine ⟨max 1 (s.max' hs), fun k ↦ ?_⟩
  by_cases hk : K ≤ k
  · have hlt := hK k hk
    rw [dist_zero_right] at hlt
    exact hlt.le.trans (le_max_left _ _)
  · push Not at hk
    have hmem : ‖f k φ‖ ∈ s := Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩
    exact (Finset.le_max' s _ hmem).trans (le_max_right _ _)

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ S, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, g i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ S, Integrable (g i) μ) :
    ∫ x, ∑ i ∈ S, g i x ∂μ = ∑ i ∈ S, ∫ x, g i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a S))
        (integrable_finset_sum_real μ S g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma exists_bound_testFunction {N : ℕ}
    (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin N), ‖phi x‖ ≤ C := by
  have hK : IsCompact (tsupport phi) := phi.hasCompactSupport
  obtain ⟨M, hM⟩ := hK.bddAbove_image phi.continuous.norm.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport phi
  · exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private lemma d1p0_memLp_volume {N : ℕ}
    (w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1) :
    Integrable (w.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) volume := by
  have hm := Lp.memLp w.1
  simp only [Opens.coe_top, Measure.restrict_univ] at hm
  exact memLp_one_iff_integrable.1 hm

private lemma d1p0TestPairing_integrable {N : ℕ}
    (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ))
    (dir : EuclideanSpace ℝ (Fin N))
    (w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1) :
    Integrable (fun x ↦ phi x * inner ℝ (w.1 x) dir) volume := by
  obtain ⟨C_phi, _, hC_phi⟩ := exists_bound_testFunction phi
  have hint_in : Integrable (fun x ↦ inner ℝ (w.1 x) dir) volume := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ dir).integrable_comp (d1p0_memLp_volume w)
  exact hint_in.bdd_mul phi.continuous.aestronglyMeasurable (ae_of_all _ hC_phi)

private def d1p0TestPairing {N : ℕ}
    (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ))
    (dir : EuclideanSpace ℝ (Fin N)) :
    StrongDual ℝ (D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1) :=
  let C_phi := Classical.choose (exists_bound_testFunction phi)
  have hC_phi := Classical.choose_spec (exists_bound_testFunction phi)
  ({ toFun := fun w ↦ ∫ x, phi x * inner ℝ (w.1 x) dir ∂volume
     map_add' := fun w₁ w₂ ↦ by
       have hcongr : (fun x ↦ phi x * inner ℝ ((w₁ + w₂).1 x) dir) =ᵐ[volume]
           fun x ↦ phi x * inner ℝ (w₁.1 x) dir + phi x * inner ℝ (w₂.1 x) dir := by
         have hae := Lp.coeFn_add w₁.1 w₂.1
         simp only [Opens.coe_top, Measure.restrict_univ] at hae
         filter_upwards [hae] with x hx
         change phi x * inner ℝ ((w₁.1 + w₂.1) x) dir = _
         rw [hx, Pi.add_apply, inner_add_left, mul_add]
       rw [integral_congr_ae hcongr,
         integral_add (d1p0TestPairing_integrable phi dir w₁)
           (d1p0TestPairing_integrable phi dir w₂)]
     map_smul' := fun c w ↦ by
       simp only [RingHom.id_apply, smul_eq_mul]
       have hcongr : (fun x ↦ phi x * inner ℝ ((c • w).1 x) dir) =ᵐ[volume]
           fun x ↦ c * (phi x * inner ℝ (w.1 x) dir) := by
         have hae := Lp.coeFn_smul c w.1
         simp only [Opens.coe_top, Measure.restrict_univ] at hae
         filter_upwards [hae] with x hx
         change phi x * inner ℝ ((c • w.1) x) dir = _
         rw [hx, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real]
         ring
       rw [integral_congr_ae hcongr, integral_const_mul] } :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1 →ₗ[ℝ] ℝ).mkContinuous
    (C_phi * ‖dir‖) fun w ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have hdom : Integrable (fun x ↦ (C_phi * ‖dir‖) * ‖w.1 x‖) volume :=
        (d1p0_memLp_volume w).norm.const_mul _
      have hpt : ∀ x, ‖phi x * inner ℝ (w.1 x) dir‖ ≤ (C_phi * ‖dir‖) * ‖w.1 x‖ := fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |phi x| ≤ C_phi := by simpa only [Real.norm_eq_abs] using hC_phi.2 x
        have h2 : |inner ℝ (w.1 x) dir| ≤ ‖w.1 x‖ * ‖dir‖ :=
          abs_real_inner_le_norm (w.1 x) dir
        calc |phi x| * |inner ℝ (w.1 x) dir|
            ≤ C_phi * (‖w.1 x‖ * ‖dir‖) := mul_le_mul h1 h2 (abs_nonneg _) hC_phi.1
          _ = (C_phi * ‖dir‖) * ‖w.1 x‖ := by ring
      have hnorm_w : ∫ x, ‖w.1 x‖ ∂volume = ‖w‖ := by
        have hm := Lp.aestronglyMeasurable w.1
        simp only [Opens.coe_top, Measure.restrict_univ] at hm
        rw [integral_norm_eq_lintegral_eNorm hm, ← eLpNorm_one_eq_lintegral_eNorm hm]
        change (eLpNorm (w.1 : _ → _) 1 volume).toReal = ‖w.1‖
        rw [Lp.norm_def]
        simp only [Opens.coe_top, Measure.restrict_univ]
      calc ‖∫ x, phi x * inner ℝ (w.1 x) dir ∂volume‖
          ≤ ∫ x, ‖phi x * inner ℝ (w.1 x) dir‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ x, (C_phi * ‖dir‖) * ‖w.1 x‖ ∂volume :=
            integral_mono (d1p0TestPairing_integrable phi dir w).norm hdom hpt
        _ = (C_phi * ‖dir‖) * ∫ x, ‖w.1 x‖ ∂volume := integral_const_mul _ _
        _ = (C_phi * ‖dir‖) * ‖w‖ := by rw [hnorm_w]

private lemma d1p0TestPairing_apply {N : ℕ}
    (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ))
    (dir : EuclideanSpace ℝ (Fin N))
    (w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1) :
    d1p0TestPairing phi dir w = ∫ x, phi x * inner ℝ (w.1 x) dir ∂volume := by
  dsimp [d1p0TestPairing]

private lemma coe_finset_sum_testFunction {N : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ))
    (x : EuclideanSpace ℝ (Fin N)) :
    (∑ i ∈ S, g i) x = ∑ i ∈ S, g i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private lemma vanishesAtInfinity_of_tendsto_setLIntegral_of_bdd {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))} {B_d1 : ℝ}
    (hv_norm : ∀ m : ℕ, ‖v m‖ ≤ B_d1)
    {w_rep : EuclideanSpace ℝ (Fin N) → ℝ} (hw_rep_meas : Measurable w_rep)
    (hlim : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun m ↦ ∫⁻ x in K, ‖(v m : EuclideanSpace ℝ (Fin N) → ℝ) x - w_rep x‖ₑ ∂volume)
        atTop (𝓝 0)) :
    VanishesAtInfinity w_rep volume := by
  rw [vanishesAtInfinity_iff]
  intro M hM
  let E_w : Set (EuclideanSpace ℝ (Fin N)) := {x | ENNReal.ofReal M < ‖w_rep x‖ₑ}
  have hE_meas : MeasurableSet E_w :=
    measurableSet_lt measurable_const hw_rep_meas.eNorm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp_sub : 0 < 1 - (N : ℝ)⁻¹ := by
    have : (N : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hN2
    linarith
  set C_sob := dotBVSobolevSharpConst (volume : Measure (EuclideanSpace ℝ (Fin N)))
  set M_ew : ℝ≥0∞ :=
    ((C_sob * ENNReal.ofReal B_d1) / ENNReal.ofReal M) ^ (1 - (N : ℝ)⁻¹)⁻¹
  have hM_ew_top : M_ew < (∞ : ℝ≥0∞) :=
    ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hexp_sub.le)
      (ENNReal.div_ne_top
        (ENNReal.mul_ne_top
          (dotBVSobolevSharpConst_lt_top (volume : Measure (EuclideanSpace ℝ (Fin N)))).ne
          ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.2 hM).ne')
  have hball_bound : ∀ R : ℝ,
      volume (E_w ∩ ball (0 : EuclideanSpace ℝ (Fin N)) R) ≤ M_ew := by
    intro R
    let S_R : Set (EuclideanSpace ℝ (Fin N)) := E_w ∩ ball (0 : EuclideanSpace ℝ (Fin N)) R
    have hS_meas : MeasurableSet S_R := hE_meas.inter measurableSet_ball
    have hK_R : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin N)) R) := isCompact_closedBall _ _
    have hL1_S : ∫⁻ x in S_R, ‖w_rep x‖ₑ ∂volume ≤
        C_sob * ENNReal.ofReal B_d1 * volume S_R ^ ((N : ℝ)⁻¹) := by
      have hlim_R := hlim (closedBall (0 : EuclideanSpace ℝ (Fin N)) R) hK_R
      have hle_m : ∀ m : ℕ,
          ∫⁻ x in S_R, ‖w_rep x‖ₑ ∂volume ≤
            (∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
              ‖(v m : _ → ℝ) x - w_rep x‖ₑ ∂volume) +
            ∫⁻ x in S_R, ‖(v m : _ → ℝ) x‖ₑ ∂volume := by
        intro m
        calc ∫⁻ x in S_R, ‖w_rep x‖ₑ ∂volume
            ≤ ∫⁻ x in S_R,
                (‖(v m : _ → ℝ) x - w_rep x‖ₑ + ‖(v m : _ → ℝ) x‖ₑ) ∂volume := by
              refine setLIntegral_mono' hS_meas fun x _ ↦ ?_
              calc ‖w_rep x‖ₑ = ‖(w_rep x - (v m : _ → ℝ) x) + (v m : _ → ℝ) x‖ₑ := by ring_nf
                _ ≤ ‖w_rep x - (v m : _ → ℝ) x‖ₑ + ‖(v m : _ → ℝ) x‖ₑ := eNorm_add_le _ _
                _ = ‖(v m : _ → ℝ) x - w_rep x‖ₑ + ‖(v m : _ → ℝ) x‖ₑ := by rw [eNorm_sub_rev]
          _ = (∫⁻ x in S_R, ‖(v m : _ → ℝ) x - w_rep x‖ₑ ∂volume) +
              ∫⁻ x in S_R, ‖(v m : _ → ℝ) x‖ₑ ∂volume :=
              lintegral_add_left'
                (((v m).locallyIntegrable.aestronglyMeasurable.restrict.sub
                  hw_rep_meas.aestronglyMeasurable.restrict).aemeasurable.eNorm) _
          _ ≤ _ := add_le_add_left
                (lintegral_mono_set (inter_subset_right.trans ball_subset_closedBall)) _
      have hS_m : ∀ m : ℕ,
          ∫⁻ x in S_R, ‖(v m : _ → ℝ) x‖ₑ ∂volume ≤
            C_sob * ENNReal.ofReal B_d1 * volume S_R ^ ((N : ℝ)⁻¹) := by
        intro m
        have hconj : Real.HolderConjugate (dotBVSobolevExp N).toReal ((N : ℝ≥0∞)).toReal := by
          refine ⟨?_, ?_, ?_⟩
          · rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
              ← ENNReal.toReal_add (ENNReal.inv_ne_top.2 (dotBVSobolevExp_ne_zero hN))
                (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega))),
              inv_dotBVSobolevExp_add_inv_eq_one hN, ENNReal.toReal_one, inv_one]
          · exact ENNReal.toReal_pos (dotBVSobolevExp_ne_zero hN) (dotBVSobolevExp_ne_top N)
          · exact ENNReal.toReal_pos (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top N)
        have hmeas_v : AEStronglyMeasurable (v m : EuclideanSpace ℝ (Fin N) → ℝ)
            (volume.restrict S_R) :=
          (v m).locallyIntegrable.aestronglyMeasurable.restrict
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq
          (volume.restrict S_R) hconj hmeas_v.eNorm (aemeasurable_const (b := (1 : ℝ≥0∞)))
        have h1_S : ∫⁻ x in S_R, ‖(v m : _ → ℝ) x‖ₑ ∂volume =
            ∫⁻ x in S_R, ‖(v m : _ → ℝ) x‖ₑ * (1 : ℝ≥0∞) ∂volume := by simp
        rw [h1_S]
        refine hholder.trans ?_
        have h1star_norm :
            (∫⁻ x in S_R, ‖(v m : _ → ℝ) x‖ₑ ^ (dotBVSobolevExp N).toReal ∂volume) ^
              (1 / (dotBVSobolevExp N).toReal) ≤ C_sob * ENNReal.ofReal B_d1 := by
          rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal (dotBVSobolevExp_ne_zero hN)
              (dotBVSobolevExp_ne_top N) hmeas_v,
            ← eLorentzNorm_same_eq_eLpNorm hmeas_v (dotBVSobolevExp N)]
          refine (eLorentzNorm_restrict_le _ _ _ _ _).trans
            ((dotBV_lorentz_embedding hN (one_le_dotBVSobolevExp hN) (v m)).1.trans ?_)
          rw [← ofReal_norm]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hv_norm m)) _
        have hN_norm :
            (∫⁻ _ in S_R, (1 : ℝ≥0∞) ^ ((N : ℝ≥0∞).toReal) ∂volume) ^
              (1 / (N : ℝ≥0∞).toReal) = volume S_R ^ ((N : ℝ)⁻¹) := by
          simp [one_div]
        rw [hN_norm]
        exact mul_le_mul_left h1star_norm _
      have hlim_sum := hlim_R.add_const (C_sob * ENNReal.ofReal B_d1 * volume S_R ^ ((N : ℝ)⁻¹))
      rw [zero_add] at hlim_sum
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_sum
        (.of_forall fun m ↦ (hle_m m).trans (add_le_add_right (hS_m m) _))
    have hmarkov : ENNReal.ofReal M * volume S_R ≤ ∫⁻ x in S_R, ‖w_rep x‖ₑ ∂volume := by
      calc ENNReal.ofReal M * volume S_R
          = ∫⁻ _ in S_R, ENNReal.ofReal M ∂volume := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in S_R, ‖w_rep x‖ₑ ∂volume :=
            setLIntegral_mono' hS_meas fun x hx ↦ hx.1.le
    by_cases hS0 : volume S_R = 0
    · change volume S_R ≤ M_ew
      rw [hS0]
      exact zero_le
    have hS_fin : volume S_R ≠ (∞ : ℝ≥0∞) :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have hS_pow0 : volume S_R ^ ((N : ℝ)⁻¹) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hS0) hS_fin).ne'
    have hS_pow_fin : volume S_R ^ ((N : ℝ)⁻¹) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hN_pos.le) hS_fin
    have hsplit : volume S_R = volume S_R ^ (1 - (N : ℝ)⁻¹) * volume S_R ^ ((N : ℝ)⁻¹) := by
      rw [← ENNReal.rpow_add _ _ hS0 hS_fin, sub_add_cancel, ENNReal.rpow_one]
    have hmul_le : ENNReal.ofReal M * volume S_R ^ (1 - (N : ℝ)⁻¹) * volume S_R ^ ((N : ℝ)⁻¹) ≤
        C_sob * ENNReal.ofReal B_d1 * volume S_R ^ ((N : ℝ)⁻¹) := by
      rw [mul_assoc, ← hsplit]
      exact hmarkov.trans hL1_S
    have hcancel : ENNReal.ofReal M * volume S_R ^ (1 - (N : ℝ)⁻¹) ≤
        C_sob * ENNReal.ofReal B_d1 :=
      (ENNReal.mul_le_mul_iff_left hS_pow0 hS_pow_fin).1 hmul_le
    have hdiv : volume S_R ^ (1 - (N : ℝ)⁻¹) ≤
        (C_sob * ENNReal.ofReal B_d1) / ENNReal.ofReal M :=
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hM).ne')
        (Or.inl ENNReal.ofReal_ne_top) |>.2 (by rw [mul_comm]; exact hcancel)
    calc volume S_R = (volume S_R ^ (1 - (N : ℝ)⁻¹)) ^ (1 - (N : ℝ)⁻¹)⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hexp_sub.ne', ENNReal.rpow_one]
      _ ≤ M_ew := ENNReal.rpow_le_rpow hdiv (inv_nonneg.2 hexp_sub.le)
  have hunion : (⋃ n : ℕ, E_w ∩ ball (0 : EuclideanSpace ℝ (Fin N)) n) = E_w := by
    rw [← inter_iUnion, iUnion_ball_nat, inter_univ]
  have hmono : Monotone fun n : ℕ ↦ E_w ∩ ball (0 : EuclideanSpace ℝ (Fin N)) n :=
    fun _ _ hnm ↦ inter_subset_inter_right E_w (Metric.ball_subset_ball (Nat.cast_le.2 hnm))
  have hEw_le : volume E_w ≤ M_ew := by
    rw [← hunion, hmono.measure_iUnion]
    exact iSup_le fun n ↦ hball_bound n
  exact hEw_le.trans_lt hM_ew_top

private lemma d1p0_tendstoWeak_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)))
    {u : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1}
    (hu : IsD1p0ScaleShiftVanishing N u) (B_d1 : ℝ)
    (j : ℕ → ℤ) (y : ℕ → EuclideanSpace ℝ (Fin N))
    (z : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1)
    (v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (hv_eq : ∀ k : ℕ, v k = D1p0.toDotBVₗᵢ hd (z k))
    (hv_norm : ∀ k : ℕ, ‖v k‖ ≤ B_d1)
    (hz_def : ∀ k : ℕ, z k = d1p0ScaleShift N (j k) ((2 : ℝ) ^ (j k) • y k) (u k)) :
    DotBV.TendstoWeak atTop v 0 := by
  refine DotBV.tendstoWeak_of_tendsto_lintegral_of_bdd (fun K hK ↦ ?_) ⟨B_d1, .of_forall hv_norm⟩
  by_contra hnot
  rw [ENNReal.tendsto_nhds_zero] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_gt⟩ := extraction_of_frequently_atTop hfreq
  have hloc_bdd : ∀ K' : Set (EuclideanSpace ℝ (Fin N)), IsCompact K' →
      K' ⊆ (⊤ : Opens (EuclideanSpace ℝ (Fin N))) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin N)), K' ⊆ (U : Set _) ∧ U ≤ ⊤ ∧ ∃ M : ℝ≥0,
        ∀ m : ℕ,
          ∫⁻ x in U, ‖(v (φ m) : EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ ∂volume ≤ M ∧
          totalVariationOn volume U (v (φ m) : EuclideanSpace ℝ (Fin N) → ℝ) ≤ M := by
    intro K' hK' _
    obtain ⟨U, hU_open, hKU, _, hU_cl⟩ :=
      exists_open_between_and_isCompact_closure hK'
        (isOpen_univ : IsOpen (univ : Set (EuclideanSpace ℝ (Fin N)))) (subset_univ K')
    refine ⟨⟨U, hU_open⟩, hKU, le_top, ?_⟩
    set C_g := garlingEmbeddingConst 1 (dotBVSobolevExp N) 1 1
      ((volume : Measure (EuclideanSpace ℝ (Fin N))) (closure U))
    have hC_g_top : C_g < (∞ : ℝ≥0∞) :=
      garlingEmbeddingConst_lt_top one_ne_zero (one_lt_dotBVSobolevExp hN)
        (hU_cl.measure_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))).ne
    set M_tot : ℝ≥0∞ :=
      C_g * (dotBVSobolevSharpConst (volume : Measure (EuclideanSpace ℝ (Fin N))) *
        ENNReal.ofReal B_d1) + ENNReal.ofReal B_d1
    have hM_tot_top : M_tot < (∞ : ℝ≥0∞) :=
      ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hC_g_top
        (ENNReal.mul_lt_top
          (dotBVSobolevSharpConst_lt_top (volume : Measure (EuclideanSpace ℝ (Fin N))))
          ENNReal.ofReal_lt_top),
        ENNReal.ofReal_lt_top⟩
    refine ⟨M_tot.toNNReal, fun m ↦ ⟨?_, ?_⟩⟩
    · rw [ENNReal.coe_toNNReal hM_tot_top.ne]
      have h1 : ∫⁻ x in U, ‖(v (φ m) : EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ ∂volume ≤
          eLorentzNorm (v (φ m) : EuclideanSpace ℝ (Fin N) → ℝ) 1 1
            (volume.restrict (closure U)) := by
        rw [← eLpNorm_one_eq_lintegral_eNorm
              (v (φ m)).locallyIntegrable.aestronglyMeasurable.restrict,
          ← eLorentzNorm_same_eq_eLpNorm
              (v (φ m)).locallyIntegrable.aestronglyMeasurable.restrict 1]
        exact eLorentzNorm_mono_measure _ _ _ (Measure.restrict_mono subset_closure le_rfl)
      have h2 := eLorentzNorm_le_of_primary_lt (v (φ m) : EuclideanSpace ℝ (Fin N) → ℝ)
        one_ne_zero (one_lt_dotBVSobolevExp hN) one_ne_zero one_ne_zero
        (by rw [Measure.restrict_apply_univ]
            exact (hU_cl.measure_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))).ne)
      rw [Measure.restrict_apply_univ] at h2
      have h3 := (eLorentzNorm_restrict_le (v (φ m) : EuclideanSpace ℝ (Fin N) → ℝ)
        (dotBVSobolevExp N) 1 (volume : Measure (EuclideanSpace ℝ (Fin N))) (closure U)).trans
        ((dotBV_lorentz_embedding hN le_rfl (v (φ m))).1)
      have h4 : dotBVSobolevSharpConst (volume : Measure (EuclideanSpace ℝ (Fin N))) *
          ‖v (φ m)‖ₑ ≤
          dotBVSobolevSharpConst (volume : Measure (EuclideanSpace ℝ (Fin N))) *
            ENNReal.ofReal B_d1 := by
        rw [← ofReal_norm]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hv_norm (φ m))) _
      exact h1.trans (h2.trans ((mul_le_mul_right (h3.trans h4) _).trans le_self_add))
    · rw [ENNReal.coe_toNNReal hM_tot_top.ne]
      refine (totalVariationOn_mono (le_top : (⟨U, hU_open⟩ : Opens _) ≤ ⊤)).trans ?_
      rw [← DotBV.ofReal_norm (v (φ m))]
      exact (ENNReal.ofReal_le_ofReal (hv_norm (φ m))).trans le_add_self
  obtain ⟨w_lim, hw_loc, ψ, hψ_mono, hψ_lim⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le
      (fun m ↦ (v (φ m)).locallyIntegrable.aestronglyMeasurable.restrict) hloc_bdd
  have hpstar := dotBVSobolevExp_ne_top (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)))
  have hexp := (inv_dotBVSobolevExp_add_inv_eq_one hd).trans inv_one.symm
  have hibp_zero : ∀ (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ))
      (dir : EuclideanSpace ℝ (Fin N)),
      ∫ x, lineDeriv ℝ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x dir * w_lim x ∂volume = 0 := by
    intro phi dir
    let Λ := d1p0TestPairing phi dir
    have hΛ_lim : Tendsto (fun m ↦ Λ (z (φ (ψ m)))) atTop (𝓝 0) := by
      have hlim0 := (hu (fun k ↦ j k) (fun k ↦ (2 : ℝ) ^ (j k) • y k) Λ).comp
        (hφ_mono.comp hψ_mono).tendsto_atTop
      have hfun_eq : ((fun k ↦ Λ (d1p0ScaleShift N (j k) ((2 : ℝ) ^ (j k) • y k) (u k))) ∘
          φ ∘ ψ) = fun m ↦ Λ (z (φ (ψ m))) := by
        ext m; simp only [Function.comp_apply, hz_def]
      rwa [hfun_eq] at hlim0
    have hpair_eq : ∀ m : ℕ,
        ∫ x, lineDeriv ℝ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x dir *
          (v (φ (ψ m)) : EuclideanSpace ℝ (Fin N) → ℝ) x ∂volume = -Λ (z (φ (ψ m))) := by
      intro m
      have hweak := ((D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp
        (z (φ (ψ m)))).hasWeakLineDerivOn dir).integral_lineDeriv_smul_eq_neg_integral_smul phi
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
        ← setIntegral_smul_eq_integral_smul] at hweak
      simp only [Opens.coe_top, setIntegral_univ, innerSL_apply_apply, smul_eq_mul] at hweak
      have hcongr1 : ∫ x, lineDeriv ℝ (phi : _ → ℝ) x dir *
            (v (φ (ψ m)) : _ → ℝ) x ∂volume =
          ∫ x, lineDeriv ℝ (phi : _ → ℝ) x dir *
            (D1p0.sobolevEmbeddingL hexp (z (φ (ψ m))) : _ → ℝ) x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [D1p0.coeFn_toDotBVₗᵢ hd (z (φ (ψ m)))] with x hx
        rw [hv_eq (φ (ψ m)), hx]
      rw [hcongr1, d1p0TestPairing_apply]
      exact hweak
    have hL1_pair : Tendsto
        (fun m ↦ ∫ x, lineDeriv ℝ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x dir *
          (v (φ (ψ m)) : EuclideanSpace ℝ (Fin N) → ℝ) x ∂volume)
        atTop
        (𝓝 (∫ x, lineDeriv ℝ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x dir * w_lim x ∂volume)) := by
      let dphi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
        TestFunction.lineDerivCLM ℝ dir phi
      have hdphi_pt : ∀ x, dphi x = lineDeriv ℝ (phi : _ → ℝ) x dir :=
        fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
      have hK_supp : IsCompact (tsupport dphi) := dphi.hasCompactSupport
      obtain ⟨M_d, hM_d⟩ := hK_supp.bddAbove_image dphi.continuous.norm.continuousOn
      set C_d := max M_d 0
      have hbound : ∀ m : ℕ,
          ‖(∫ x, lineDeriv ℝ (phi : _ → ℝ) x dir * (v (φ (ψ m)) : _ → ℝ) x ∂volume) -
            ∫ x, lineDeriv ℝ (phi : _ → ℝ) x dir * w_lim x ∂volume‖ ≤
            C_d * (∫⁻ x in tsupport dphi,
              ‖(v (φ (ψ m)) : _ → ℝ) x - w_lim x‖ₑ ∂volume).toReal := by
        intro m
        have hint1 : Integrable (fun x ↦ lineDeriv ℝ (phi : _ → ℝ) x dir *
            (v (φ (ψ m)) : _ → ℝ) x) volume := by
          simpa only [hdphi_pt, smul_eq_mul] using
            dphi.integrable_smul ((v (φ (ψ m))).locallyIntegrable.locallyIntegrableOn ⊤)
        have hint2 : Integrable (fun x ↦ lineDeriv ℝ (phi : _ → ℝ) x dir * w_lim x) volume := by
          simpa only [hdphi_pt, smul_eq_mul] using dphi.integrable_smul hw_loc
        rw [← integral_sub hint1 hint2]
        have hsupp_eq : ∫ x, (lineDeriv ℝ (phi : _ → ℝ) x dir * (v (φ (ψ m)) : _ → ℝ) x -
              lineDeriv ℝ (phi : _ → ℝ) x dir * w_lim x) ∂volume =
            ∫ x in tsupport dphi, (lineDeriv ℝ (phi : _ → ℝ) x dir * (v (φ (ψ m)) : _ → ℝ) x -
              lineDeriv ℝ (phi : _ → ℝ) x dir * w_lim x) ∂volume := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
          have h0 : lineDeriv ℝ (phi : _ → ℝ) x dir = 0 := by
            rw [← hdphi_pt]; exact image_eq_zero_of_notMem_tsupport hx
          simp [h0]
        rw [hsupp_eq]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hw_loc_univ : LocallyIntegrable w_lim volume :=
          locallyIntegrableOn_univ.1 (by simpa using hw_loc)
        have hint_diff : IntegrableOn (fun x ↦ ‖(v (φ (ψ m)) : _ → ℝ) x - w_lim x‖)
            (tsupport dphi) volume :=
          (((v (φ (ψ m))).locallyIntegrable.sub hw_loc_univ).integrableOn_isCompact hK_supp).norm
        calc ∫ x in tsupport dphi,
              ‖lineDeriv ℝ (phi : _ → ℝ) x dir * (v (φ (ψ m)) : _ → ℝ) x -
                lineDeriv ℝ (phi : _ → ℝ) x dir * w_lim x‖ ∂volume
            ≤ ∫ x in tsupport dphi,
                C_d * ‖(v (φ (ψ m)) : _ → ℝ) x - w_lim x‖ ∂volume := by
              refine setIntegral_mono_on (hint1.sub hint2).norm.integrableOn
                (hint_diff.const_mul C_d) (isClosed_tsupport _).measurableSet fun x hx ↦ ?_
              rw [← mul_sub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, ← hdphi_pt]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact (hM_d ⟨x, hx, rfl⟩).trans (le_max_left _ _)
          _ = C_d * ∫ x in tsupport dphi, ‖(v (φ (ψ m)) : _ → ℝ) x - w_lim x‖ ∂volume :=
              integral_const_mul _ _
          _ = C_d * (∫⁻ x in tsupport dphi,
                ‖(v (φ (ψ m)) : _ → ℝ) x - w_lim x‖ₑ ∂volume).toReal := by
              congr 1
              change ∫ x in tsupport dphi, ‖((v (φ (ψ m)) : _ → ℝ) - w_lim) x‖ ∂volume = _
              rw [integral_norm_eq_lintegral_eNorm
                (((v (φ (ψ m))).locallyIntegrable.sub hw_loc_univ).aestronglyMeasurable.restrict)]
              rfl
      have hrhs_lim : Tendsto
          (fun m ↦ C_d * (∫⁻ x in tsupport dphi,
            ‖(v (φ (ψ m)) : _ → ℝ) x - w_lim x‖ₑ ∂volume).toReal) atTop (𝓝 0) := by
        have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (hψ_lim _ hK_supp (subset_univ _))
        simpa using h1.const_mul C_d
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_lim
    have hneg_lim : Tendsto (fun m ↦ -Λ (z (φ (ψ m)))) atTop (𝓝 0) := by
      simpa using hΛ_lim.neg
    simp_rw [hpair_eq] at hL1_pair
    exact tendsto_nhds_unique hL1_pair hneg_lim
  have htv_zero : totalVariationOn volume ⊤ w_lim = 0 := by
    refine le_antisymm ?_ zero_le
    refine totalVariationOn_le_iff.2 fun Φ _ ↦ ?_
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
    let ψ_comp : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) →
        𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
      fun k ↦ TestFunction.postcompCLM (innerSL ℝ (b k)) Φ
    have hΦ_sum : Φ = ∑ k,
        TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b k)) (ψ_comp k) := by
      ext1 x; simp [ψ_comp, b.sum_repr']
    have hdiv : ∀ x, divergenceCLM Φ x =
        ∑ k, lineDeriv ℝ (ψ_comp k : _ → ℝ) x (b k) := fun x ↦ by
      conv_lhs => rw [hΦ_sum]
      simp only [map_sum, divergenceCLM_postcompCLM_toSpanSingleton]
      rw [coe_finset_sum_testFunction]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact TestFunction.lineDerivCLM_apply_of_le (v := b k) (f := ψ_comp k) le_top
    have hint_k : ∀ k,
        Integrable (fun x ↦ lineDeriv ℝ (ψ_comp k : _ → ℝ) x (b k) * w_lim x) volume := by
      intro k
      let dψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
        TestFunction.lineDerivCLM ℝ (b k) (ψ_comp k)
      have hdψ : (dψ : _ → ℝ) = fun x ↦ lineDeriv ℝ (ψ_comp k : _ → ℝ) x (b k) :=
        funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
      simpa only [hdψ, smul_eq_mul] using dψ.integrable_smul hw_loc
    have hint_eq : ∫ x, divergenceCLM Φ x * w_lim x ∂volume = 0 := by
      simp_rw [hdiv, Finset.sum_mul]
      rw [integral_finset_sum_real volume Finset.univ _ fun k _ ↦ hint_k k]
      exact Finset.sum_eq_zero fun k _ ↦ hibp_zero (ψ_comp k) (b k)
    change ENNReal.ofReal (∫ x, divergenceCLM Φ x * w_lim x ∂volume) ≤ 0
    rw [hint_eq]
    simp
  have hw_loc_univ : LocallyIntegrable w_lim volume :=
    locallyIntegrableOn_univ.1 (by simpa using hw_loc)
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_totalVariationOn_eq_zero hw_loc_univ htv_zero
  let w_rep : EuclideanSpace ℝ (Fin N) → ℝ := hw_loc_univ.aestronglyMeasurable.mk w_lim
  have hw_rep_meas : Measurable w_rep :=
    hw_loc_univ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw_rep_ae : w_rep =ᵐ[volume] w_lim := hw_loc_univ.aestronglyMeasurable.ae_eq_mk.symm
  have hvan_w : VanishesAtInfinity w_rep volume := by
    refine vanishesAtInfinity_of_tendsto_setLIntegral_of_bdd hN (fun m ↦ hv_norm (φ (ψ m)))
      hw_rep_meas fun K' hK' ↦ ?_
    refine (hψ_lim K' hK' (subset_univ _)).congr fun m ↦ lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hw_rep_ae] with x hx
    rw [hx]
  have hc0 : c = 0 :=
    (hvan_w.congr_ae (hw_rep_ae.trans hc)).const_eq_zero (measure_univ_of_isAddLeftInvariant _)
  have hw0 : w_lim =ᵐ[volume] 0 := hc.trans (.of_forall fun _ ↦ hc0)
  have hK_lim0 : Tendsto (fun m ↦ ∫⁻ x in K, ‖(v (φ (ψ m)) : _ → ℝ) x‖ₑ ∂volume) atTop (𝓝 0) := by
    refine (hψ_lim K hK (subset_univ _)).congr fun m ↦ lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hw0] with x hx
    rw [hx, Pi.zero_apply, sub_zero]
  have hK_ge : ∀ m : ℕ, ε ≤ ∫⁻ x in K, ‖(v (φ (ψ m)) : _ → ℝ) x‖ₑ ∂volume := by
    intro m
    refine (hφ_gt (ψ m)).le.trans_eq (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae
      (DotBV.coeFn_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))))] with x hx0
    rw [hx0, Pi.zero_apply, sub_zero]
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hK_lim0 (.of_forall hK_ge))) hε

/-- **Theorem 2.3 (`BV.tex`, line 231).** For $N \ge 2$ and $1 < q \le \infty$, the homogeneous
Sobolev embedding $\dot{W}^{1,1}(\mathbb{R}^N) \hookrightarrow L^{1^\ast, q}(\mathbb{R}^N)$ is
cocompact with respect to the scaling-translation group $\mathcal{D}$. -/
theorem d1p0_cocompact {N : ℕ} [NeZero N] (hN : 2 ≤ N) {q : ℝ≥0∞} (hq1 : 1 < q) :
    IsD1p0ScaleShiftCocompact N hN q := by
  classical
  intro u hu
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    simpa [finrank_euclideanSpace_fin] using hN
  dsimp only
  suffices hvan : IsScaleShiftVanishing N (fun k ↦ D1p0.toDotBVₗᵢ hd (u k)) from
    (isScaleShiftCocompact_iff N q).1 (dotBV_cocompact hN hq1) _ hvan
  have hbnd : ∃ C : ℝ, ∀ k : ℕ, ‖u k‖ ≤ C := by
    have h0 : ∀ k : ℕ, d1p0ScaleShift N 0 0 (u k) = u k := by
      intro k
      apply (D1p0.toDotBVₗᵢ hd).injective
      rw [toDotBVₗᵢ_d1p0ScaleShift hd 0 0 (u k), smul_zero, DotBV.scaleShift_zero_zero]
      rfl
    have hpt : ∀ φ : StrongDual ℝ (D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1),
        ∃ Cφ : ℝ, ∀ k : ℕ, ‖ContinuousLinearMap.apply ℝ ℝ (u k) φ‖ ≤ Cφ := by
      intro φ
      refine exists_norm_le_of_tendsto_zero_apply (fun ψ ↦ ?_) φ
      have hlim' := hu (fun _ ↦ 0) (fun _ ↦ 0) ψ
      simp_rw [h0] at hlim'
      simpa [ContinuousLinearMap.apply_apply] using hlim'
    obtain ⟨C, hC⟩ := banach_steinhaus hpt
    refine ⟨max C 0, fun k ↦ ?_⟩
    have hle : ‖u k‖ ≤ C := by
      refine NormedSpace.norm_le_dual_bound ℝ (u k) ((norm_nonneg _).trans (hC 0)) fun φ ↦ ?_
      calc ‖φ (u k)‖ = ‖ContinuousLinearMap.apply ℝ ℝ (u k) φ‖ := rfl
        _ ≤ ‖ContinuousLinearMap.apply ℝ ℝ (u k)‖ * ‖φ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖φ‖ := mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
    exact hle.trans (le_max_left _ _)
  obtain ⟨C_d1, hC_d1⟩ := hbnd
  set B_d1 : ℝ := max C_d1 0
  have hB_d1 : ∀ k : ℕ, ‖u k‖ ≤ B_d1 := fun k ↦ (hC_d1 k).trans (le_max_left _ _)
  rw [isScaleShiftVanishing_iff]
  intro j y
  let z : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 1 := fun k ↦
    d1p0ScaleShift N (j k) ((2 : ℝ) ^ (j k) • y k) (u k)
  let v : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N))) := fun k ↦
    DotBV.scaleShift (j k) (y k) (D1p0.toDotBVₗᵢ hd (u k))
  have hv_eq : ∀ k : ℕ, v k = D1p0.toDotBVₗᵢ hd (z k) := fun k ↦ by
    dsimp [v, z]
    set uk := u k
    rw [toDotBVₗᵢ_d1p0ScaleShift hd (j k) ((2 : ℝ) ^ (j k) • y k) uk, smul_smul,
      ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_smul]
  have hv_norm : ∀ k : ℕ, ‖v k‖ ≤ B_d1 := fun k ↦ by
    rw [hv_eq k, (D1p0.toDotBVₗᵢ hd).norm_map]
    exact ((d1p0ScaleShift N (j k) ((2 : ℝ) ^ (j k) • y k)).norm_map (u k)).le.trans (hB_d1 k)
  exact d1p0_tendstoWeak_zero hN hd hu B_d1 j y z v hv_eq hv_norm fun _ ↦ rfl

end MainTheorems

end Papers.arxiv_2112_02327
