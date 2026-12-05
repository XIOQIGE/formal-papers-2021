module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, "$$\varepsilon
   $$-Isometric Dimension Reduction for Incompressible Subsets of $$\ell _p$$",
   arXiv:2109.06602, https://arxiv.org/abs/2109.06602, DOI:
   https://doi.org/10.1007/s00454-023-00587-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SphereSupNorm
public import Papers.arxiv_2109_06602.BoundedReduction

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `(ε, 1)`-Isometric Dimension Reduction in Hilbert Spaces

Formalization of the Sphere Expected-Max Claim, Corollary `\label{cor:l2}`, the qualitative
`(ε, 1)`-isometric dimension-reduction theorem for `B_{ℓ_2}`, and a non-degenerate `L_2([0, 1])`
witness from Section 2.2 of Alexandros Eskenazis, *$\varepsilon$-isometric dimension reduction for
incompressible subsets of $\ell_p$* (`quasi-dimension.tex`).

## Main declarations

- `Papers.arxiv_2109_06602.sphere_linfty_expected_max_le`: expected-maximum `L_∞^n` bound for
  uniform random vectors on `S^{n-1}`.
- `Papers.arxiv_2109_06602.exists_hilbert_epsIsometric`: `\label{cor:l2}`
  (`d ≤ C * (log n)^3 / ε^4`).
- `Papers.arxiv_2109_06602.admitsEpsIsometricDimReduction_lp_two`: `B_{ℓ_2}` admits
  `(ε, 1)`-isometric dimension reduction for every `0 < ε < 1`.
- `Papers.arxiv_2109_06602.hilbert_bounded_lp_two_witness`: non-degenerate `L_2([0, 1])`
  witness.

## Source correspondence

- `quasi-dimension.tex`:
  - Sec. 2.2 (`L342–345`): `Papers.arxiv_2109_06602.sphere_linfty_expected_max_le`.
  - Sec. 2.2 (`L328–383`):
    `Papers.arxiv_2109_06602.exists_hilbert_epsIsometric`,
    `Papers.arxiv_2109_06602.admitsEpsIsometricDimReduction_lp_two`.

## Formalization Notes

None.
-/

public section

open ProbabilityTheory InnerProductSpace MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2109_06602

/-- Expected-maximum `L_∞^n` bound for `n` (not necessarily independent) uniform random vectors
on the Euclidean unit sphere (`S^{n-1} ⊆ ℝⁿ`). -/
theorem sphere_linfty_expected_max_le :
    ∃ S : ℝ, 0 < S ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
      (hn : 2 ≤ n) (X : Fin n → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (∀ i, HasLaw (X i) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) →
      ∫ ω, (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        fun i ↦ √(n : ℝ) * ‖WithLp.toLp ∞ (X i ω : EuclideanSpace ℝ (Fin n)).ofLp‖) ∂P ≤
        S * √(Real.log n) :=
  ⟨5, by norm_num, fun {Ω} _ _ {n} hn X hX ↦
    integral_iSup_linfty_le_of_hasLaw_uniformSphere_self hn hX⟩

private noncomputable def euclPadLeft {m n : ℕ} (hmn : m ≤ n) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 fun k : Fin n ↦ if hk : k.1 < m then u ⟨k.1, hk⟩ else 0
  map_add' u v := by ext k; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c u := by
    ext k; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp
  norm_map' u := by
    let f : ℕ → ℝ := fun k ↦ if hk : k < m then ‖u ⟨k, hk⟩‖ ^ 2 else 0
    have h1 : ∑ k : Fin n, ‖if hk : k.1 < m then u ⟨k.1, hk⟩ else 0‖ ^ 2 =
        ∑ k ∈ Finset.range n, f k := by
      rw [← Fin.sum_univ_eq_sum_range f n]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; split_ifs <;> simp
    have h2 : ∑ j : Fin m, ‖u j‖ ^ 2 = ∑ j ∈ Finset.range m, f j := by
      rw [← Fin.sum_univ_eq_sum_range f m]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; simp [j.2]
    have h0 : ∑ k ∈ Finset.Ico m n, f k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by dsimp [f]; simp [not_lt.mpr (Finset.mem_Ico.mp hk).1]
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    change √(∑ k : Fin n, ‖if hk : k.1 < m then u ⟨k.1, hk⟩ else 0‖ ^ 2) =
      √(∑ j : Fin m, ‖u j‖ ^ 2)
    rw [h1, ← Finset.sum_range_add_sum_Ico f hmn, h0, add_zero, h2]

/-- `(ε, 1)`-isometric dimension reduction into `ℓ_2^d` for `n` points in the unit ball of any
real Hilbert space, with `d ≤ C * (log n)^3 / ε^4`. -/
theorem exists_hilbert_epsIsometric :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
      (x : Fin n → H), (∀ i, x i ∈ Metric.closedBall (0 : H) 1) → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ (d : ℕ) (y : Fin n → PiLp 2 (fun _ : Fin d ↦ ℝ)),
        (d : ℝ) ≤ C * (Real.log n) ^ 3 / ε ^ 4 ∧
        ∀ i j : Fin n, ‖x i - x j‖ - ε ≤ ‖y i - y j‖ ∧ ‖y i - y j‖ ≤ ‖x i - x j‖ + ε := by
  refine ⟨320000 * Real.exp 1 ^ 2, by positivity, ?_⟩
  intro H _ _ n x hx ε hε0 hε1
  by_cases hn2 : n < 2
  · refine ⟨0, fun _ ↦ 0, ?_, fun i j ↦ ?_⟩
    · have hlog : 0 ≤ Real.log n := by
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> simp
      simpa using div_nonneg (mul_nonneg (by positivity) (pow_nonneg hlog 3)) (pow_nonneg hε0.le 4)
    · have hij : i = j := Fin.ext (by omega)
      simp only [hij, sub_self, norm_zero]
      exact ⟨by linarith, by linarith⟩
  · have hn2' : 2 ≤ n := Nat.le_of_not_lt hn2
    have hn_nz : NeZero n := ⟨by omega⟩
    let V : Submodule ℝ H := Submodule.span ℝ (Set.range x)
    have hV_fin : Module.Finite ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range x)
    have hV_rank : Module.finrank ℝ V ≤ n := by
      change (Set.range x).finrank ℝ ≤ n
      simpa only [Fintype.card_fin] using finrank_range_le_card (R := ℝ) x
    let b := stdOrthonormalBasis ℝ V
    let ιV := euclPadLeft hV_rank
    let w : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
      ιV (b.repr ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩)
    have hw_dist : ∀ i j : Fin n, ‖w i - w j‖ = ‖x i - x j‖ := fun i j ↦ by
      dsimp [w]; rw [← map_sub, ιV.norm_map, ← map_sub, b.repr.norm_map]; rfl
    have hw_norm : ∀ i : Fin n, ‖w i‖ ≤ 1 := fun i ↦ by
      dsimp [w]; rw [ιV.norm_map, b.repr.norm_map]
      simpa [Metric.mem_closedBall, dist_zero_right] using hx i
    let w' : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ √(n : ℝ) • w i
    have hw'_norm : ∀ i : Fin n, ‖w' i‖ ≤ √(n : ℝ) := fun i ↦ by
      dsimp [w']; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg n) (hw_norm i)
    obtain ⟨g, hg⟩ := exists_orthogonalGroup_linfty_le hn2' (by omega : 1 ≤ n)
      w' hw'_norm
    let U := MvPolynomial.orthogonalGroupToLinearIsometryEquiv g
    let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ U (w i)
    have hu_coord : ∀ i k : Fin n, |√(n : ℝ) * (u i) k| ≤ 5 * √(Real.log n) := fun i k ↦ by
      have hmax := hg i
      rw [max_self] at hmax
      have hpt : ‖(WithLp.toLp ∞ (U (w' i)).ofLp) k‖ ≤ ‖WithLp.toLp ∞ (U (w' i)).ofLp‖ :=
        PiLp.norm_apply_le (WithLp.toLp ∞ (U (w' i)).ofLp) k
      have heq : (WithLp.toLp ∞ (U (w' i)).ofLp) k = √(n : ℝ) * (u i) k := by
        change (U (√(n : ℝ) • w i)).ofLp k = √(n : ℝ) * (U (w i)).ofLp k
        rw [map_smul]; rfl
      rw [heq, Real.norm_eq_abs] at hpt
      exact hpt.trans hmax
    let μn := uniformFinMeasure n
    let fx : Fin n → Fin n → ℝ := fun i k ↦ √(n : ℝ) * (u i) k
    let x' : Fin n → MeasureTheory.Lp ℝ (ENNReal.ofReal 2) μn := fun i ↦
      (memLp_uniformFinMeasure n (ENNReal.ofReal 2) (fx i)).toLp (fx i)
    have hx'_dist : ∀ i j : Fin n, ‖x' i - x' j‖ = ‖x i - x j‖ := fun i j ↦ by
      have hsub_toLp : x' i - x' j =
          (memLp_uniformFinMeasure n (ENNReal.ofReal 2) (fx i - fx j)).toLp
            (fx i - fx j) := by
        dsimp [x']; rw [MeasureTheory.MemLp.toLp_sub]
      rw [hsub_toLp, norm_toLp_uniformFinMeasure_eq n (by norm_num)
        ENNReal.ofReal_ne_top (fx i - fx j)]
      have hsum_eq : (∑ k : Fin n, |(fx i - fx j) k| ^ (2 : ℝ)) / (n : ℝ) =
          ‖u i - u j‖ ^ 2 := by
        have hterm : ∀ k : Fin n, |(fx i - fx j) k| ^ (2 : ℝ) =
            (n : ℝ) * |(u i - u j) k| ^ 2 := fun k ↦ by
          simp only [Pi.sub_apply, fx, ← mul_sub, Real.rpow_two, abs_mul, mul_pow,
            abs_of_nonneg (Real.sqrt_nonneg n), Real.sq_sqrt (Nat.cast_nonneg n), PiLp.sub_apply]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), PiLp.norm_eq_of_L2,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs]
      rw [show (ENNReal.ofReal 2).toReal = 2 by norm_num, hsum_eq, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (norm_nonneg _), show u i - u j = U (w i - w j) from (map_sub U _ _).symm,
        U.norm_map, hw_dist i j]
    let L : ℝ := 5 * √(Real.log n)
    have hL_nn : 0 ≤ L := by positivity
    have hx'_L : ∀ i : Fin n,
        MeasureTheory.eLpNorm (x' i : Fin n → ℝ) ⊤ μn ≤ ENNReal.ofReal L := fun i ↦ by
      have htop_le : ‖(memLp_uniformFinMeasure n ⊤ (fx i)).toLp (fx i)‖ ≤ L := by
        rw [norm_toLp_uniformFinMeasure_top_eq n (fx i)]
        exact Real.iSup_le (fun k ↦ hu_coord i k) hL_nn
      have heLp_eq : MeasureTheory.eLpNorm (x' i : Fin n → ℝ) ⊤ μn =
          MeasureTheory.eLpNorm ((memLp_uniformFinMeasure n ⊤ (fx i)).toLp (fx i) :
            Fin n → ℝ) ⊤ μn :=
        MeasureTheory.eLpNorm_congr_ae
          ((memLp_uniformFinMeasure n (ENNReal.ofReal 2) (fx i)).coeFn_toLp.trans
            (memLp_uniformFinMeasure n ⊤ (fx i)).coeFn_toLp.symm)
      rw [heLp_eq, ← ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top _),
        ← MeasureTheory.Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal htop_le
    obtain ⟨d, y', hd, hdist'⟩ :=
      exists_lp_epsIsometric_of_eLpNorm_top_le 2 (by norm_num) μn x' hL_nn hx'_L
        (sq_pos_of_pos hε0) (by nlinarith)
    let y : Fin n → PiLp 2 (fun _ : Fin d ↦ ℝ) := fun i ↦ WithLp.toLp 2 (y' i).ofLp
    have hy_norm : ∀ i j : Fin n, ‖y i - y j‖ = ‖y' i - y' j‖ := fun i j ↦ by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [PiLp.norm_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
        PiLp.norm_eq_sum (by norm_num : 0 < (ENNReal.ofReal 2).toReal)]
      have hsum : ∑ s : Fin d, ‖(y i - y j) s‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ s : Fin d, ‖(y' i - y' j) s‖ ^ (ENNReal.ofReal 2).toReal :=
        Finset.sum_congr rfl fun s _ ↦ by
          have hcoord : (y i - y j) s = (y' i - y' j) s := rfl
          rw [hcoord, h2]
      rw [hsum, h2]
    refine ⟨d, y, ?_, ?_⟩
    · refine hd.trans_eq ?_
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hL_pow : (2 * L) ^ (2 * (2 : ℝ)) = 10000 * (Real.log n) ^ 2 := by
        dsimp [L]
        rw [show 2 * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, mul_pow,
          show √(Real.log n) ^ 4 = (√(Real.log n) ^ 2) ^ 2 by ring, Real.sq_sqrt hlog_nn]
        ring
      rw [hL_pow]; ring
    · intro i j
      rcases hdist' i j with ⟨h1, h2⟩
      rw [Real.rpow_two, Real.rpow_two, hx'_dist i j, ← hy_norm i j] at h1 h2
      have habs : |‖y i - y j‖ ^ 2 - ‖x i - x j‖ ^ 2| ≤ ε ^ 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hsub_le := abs_sub_le_sqrt_abs_sq_sub_sq (norm_nonneg (y i - y j))
        (norm_nonneg (x i - x j))
      have hsqrt_le : √|‖y i - y j‖ ^ 2 - ‖x i - x j‖ ^ 2| ≤ ε :=
        (Real.sqrt_le_sqrt habs).trans_eq (Real.sqrt_sq hε0.le)
      have hres := abs_le.mp (hsub_le.trans hsqrt_le)
      exact ⟨by linarith, by linarith⟩

private noncomputable def piLpTwoToLpSeq (d : ℕ) :
    PiLp 2 (fun _ : Fin d ↦ ℝ) →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun v := ⟨fun m : ℕ ↦ if hm : m < d then v ⟨m, hm⟩ else 0, by
    change Memℓp (fun m : ℕ ↦ if hm : m < d then v ⟨m, hm⟩ else 0) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact summable_of_ne_finset_zero (s := Finset.range d) fun m hm ↦ by
      simp [show ¬ m < d by simpa [Finset.mem_range] using hm]⟩
  map_add' u v := by ext m; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' c u := by
    ext m; simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), PiLp.norm_eq_of_L2]
    let f : ℕ → ℝ := fun m ↦ if hm : m < d then ‖v ⟨m, hm⟩‖ ^ 2 else 0
    have hsum1 : ∑' m : ℕ, ‖if hm : m < d then v ⟨m, hm⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal =
        ∑ m ∈ Finset.range d, f m := by
      rw [tsum_eq_sum (s := Finset.range d)]
      · exact Finset.sum_congr rfl fun m hm ↦ by simp [f, Finset.mem_range.mp hm]
      · intro m hm; simp [show ¬ m < d by simpa [Finset.mem_range] using hm]
    have hsum2 : ∑ j : Fin d, ‖v j‖ ^ 2 = ∑ m ∈ Finset.range d, f m := by
      rw [← Fin.sum_univ_eq_sum_range f d]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [f, j.2]
    change (∑' m : ℕ, ‖if hm : m < d then v ⟨m, hm⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal) ^
        (1 / (2 : ℝ≥0∞).toReal) = √(∑ j : Fin d, ‖v j‖ ^ 2)
    rw [hsum1, ← hsum2, show (2 : ℝ≥0∞).toReal = 2 by norm_num, one_div, Real.sqrt_eq_rpow]
    norm_num

/-- `B_{ℓ_2}` admits `(ε, 1)`-isometric dimension reduction for every `0 < ε < 1`. -/
theorem admitsEpsIsometricDimReduction_lp_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    AdmitsEpsIsometricDimReduction (lp (fun _ : ℕ ↦ ℝ) 2) ε 1 := by
  rw [admitsEpsIsometricDimReduction_iff]
  obtain ⟨C, hC_pos, hred⟩ := exists_hilbert_epsIsometric
  let k : ℕ → ℕ := fun n ↦ max 1 (Nat.floor (C * (Real.log n) ^ 3 / ε ^ 4))
  refine ⟨k, fun n ↦ le_max_left _ _, ?_, ?_⟩
  · have htend_log_div : Filter.Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have htend_loglog : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n)
        Filter.atTop (nhds 0) :=
      (htend_log_div.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
    have htend_const : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + C / ε ^ 4) / Real.log n)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have htend_upper : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (1 + C / ε ^ 4) / Real.log n +
          3 * (Real.log (Real.log n) / Real.log n)) Filter.atTop (nhds 0) := by
      simpa using htend_const.add (htend_loglog.const_mul 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast le_max_left 1 _))
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog_gt1 : 1 < Real.log (n : ℝ) :=
        (Real.log_three_gt_d9.trans_le' (by norm_num)).trans_le (Real.log_le_log (by norm_num) hn3)
      have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
      have hk_le : (k n : ℝ) ≤ (1 + C / ε ^ 4) * (Real.log n) ^ 3 := by
        have hfl_nn : 0 ≤ C * (Real.log n) ^ 3 / ε ^ 4 :=
          div_nonneg (mul_nonneg hC_pos.le (pow_nonneg hlog_pos.le 3)) (pow_nonneg hε0.le 4)
        have hk_real : (k n : ℝ) ≤ max 1 (C * (Real.log n) ^ 3 / ε ^ 4) := by
          dsimp [k]; push_cast; exact max_le_max le_rfl (Nat.floor_le hfl_nn)
        have hpow_ge1 : 1 ≤ (Real.log n) ^ 3 := one_le_pow₀ hlog_gt1.le
        have h1 : 1 ≤ (1 + C / ε ^ 4) * (Real.log n) ^ 3 := by
          have : 1 ≤ 1 + C / ε ^ 4 := le_add_of_nonneg_right (by positivity)
          nlinarith
        have h2 : C * (Real.log n) ^ 3 / ε ^ 4 ≤ (1 + C / ε ^ 4) * (Real.log n) ^ 3 := by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlog_pos.le 3)
        exact hk_real.trans (max_le h1 h2)
      have hk_pos : (0 : ℝ) < k n := by
        have : 1 ≤ k n := le_max_left _ _; exact_mod_cast (by omega : 0 < k n)
      have hlog_k_le : Real.log (k n : ℝ) ≤
          Real.log (1 + C / ε ^ 4) + 3 * Real.log (Real.log n) := by
        have h1 := Real.log_le_log hk_pos hk_le
        rwa [Real.log_mul (by positivity) (pow_pos hlog_pos 3).ne', Real.log_pow] at h1
      simpa [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hlog_k_le hlog_pos.le
  · intro n x hx
    obtain ⟨d, y₀, hd, hdist⟩ := hred x hx hε0 hε1
    let φ := piLpTwoToLpSeq d
    let F : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := LinearMap.range φ.toLinearMap
    have hF_fin : Module.Finite ℝ F := Module.Finite.range φ.toLinearMap
    have hF_rank : Module.finrank ℝ F ≤ k n := by
      have h1 : Module.finrank ℝ F ≤ Module.finrank ℝ (PiLp 2 (fun _ : Fin d ↦ ℝ)) :=
        LinearMap.finrank_range_le φ.toLinearMap
      have h2 : Module.finrank ℝ (PiLp 2 (fun _ : Fin d ↦ ℝ)) = d := finrank_euclideanSpace_fin
      exact (h1.trans_eq h2).trans (le_trans (Nat.le_floor hd) (le_max_right _ _))
    let y : Fin n → F := fun i ↦ ⟨φ (y₀ i), LinearMap.mem_range_self _ _⟩
    refine ⟨F, hF_fin, hF_rank, y, fun i j ↦ ?_⟩
    have hy_eq : ‖(y i : lp (fun _ : ℕ ↦ ℝ) 2) - (y j : lp (fun _ : ℕ ↦ ℝ) 2)‖ =
        ‖y₀ i - y₀ j‖ := by
      change ‖φ (y₀ i) - φ (y₀ j)‖ = ‖y₀ i - y₀ j‖
      rw [← map_sub, φ.norm_map]
    simpa only [Real.rpow_one, hy_eq] using hdist i j

/-- Non-degenerate intended-domain witness in `L_2([0, 1])`: the Lebesgue restriction `μ₀` on
`[0, 1]` is a probability measure, `x₀ = 1` and `x₁ = id` are linearly independent `L_∞`-bounded
vectors with explicit distance `√(1 / 3)`, and both `exists_lp_epsIsometric_of_eLpNorm_top_le` and
`exists_hilbert_epsIsometric` produce positive-distance finite-dimensional embeddings. -/
theorem hilbert_bounded_lp_two_witness :
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    IsProbabilityMeasure μ₀ ∧
    ∃ x : Fin 2 → Lp ℝ 2 μ₀,
      LinearIndependent ℝ x ∧
      ‖x 0 - x 1‖ = √(1 / 3) ∧
      0 < ‖x 0 - x 1‖ ∧
      (∀ i, eLpNorm (x i : ℝ → ℝ) ⊤ μ₀ ≤ ENNReal.ofReal 1) ∧
      (∀ i, x i ∈ Metric.closedBall (0 : Lp ℝ 2 μ₀) 1) ∧
      (∃ (d : ℕ) (y : Fin 2 → PiLp 2 (fun _ : Fin d ↦ ℝ)),
        0 < ‖y 0 - y 1‖ ∧
        ‖x 0 - x 1‖ - 1 / 2 ≤ ‖y 0 - y 1‖ ∧
        ‖y 0 - y 1‖ ≤ ‖x 0 - x 1‖ + 1 / 2) ∧
      (∃ (d : ℕ) (y : Fin 2 → PiLp (ENNReal.ofReal 2) (fun _ : Fin d ↦ ℝ)),
        (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * 1) ^ (2 * 2) * Real.log 2 / (1 / 4) ^ 2 ∧
        0 < ‖y 0 - y 1‖ ∧
        ‖x 0 - x 1‖ ^ (2 : ℝ) - 1 / 4 ≤ ‖y 0 - y 1‖ ^ (2 : ℝ) ∧
        ‖y 0 - y 1‖ ^ (2 : ℝ) ≤ ‖x 0 - x 1‖ ^ (2 : ℝ) + 1 / 4) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    simp [μ₀, Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩
  have hbd_id : ∀ {q : ℝ≥0∞}, MemLp (fun t : ℝ ↦ t) q μ₀ := fun {q} ↦
    MemLp.of_bound continuous_id.aestronglyMeasurable 1
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2)
  let x₀ : Lp ℝ 2 μ₀ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let x₁ : Lp ℝ 2 μ₀ := (hbd_id (q := 2)).toLp (fun t ↦ t)
  let x : Fin 2 → Lp ℝ 2 μ₀ := ![x₀, x₁]
  have hx₀_ae : (x₀ : ℝ → ℝ) =ᵐ[μ₀] fun _ ↦ 1 := (memLp_const (1 : ℝ)).coeFn_toLp
  have hx₁_ae : (x₁ : ℝ → ℝ) =ᵐ[μ₀] fun t ↦ t := (hbd_id (q := 2)).coeFn_toLp
  have hint_00 : ‖x₀‖ ^ 2 = 1 := by
    have hae : (fun t ↦ @inner ℝ ℝ _ (x₀ t) (x₀ t)) =ᵐ[μ₀] fun _ ↦ (1 : ℝ) :=
      hx₀_ae.mono fun t ht ↦ by simp [ht]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hae, integral_const]
    simp [measureReal_def]
  have hint_11 : ‖x₁‖ ^ 2 = 1 / 3 := by
    have hae : (fun t ↦ @inner ℝ ℝ _ (x₁ t) (x₁ t)) =ᵐ[μ₀] fun t : ℝ ↦ t ^ 2 :=
      hx₁_ae.mono fun t ht ↦ by simp [ht, sq]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hae,
      show ∫ t, t ^ 2 ∂μ₀ = ∫ t in (0 : ℝ)..1, t ^ 2 from by
        rw [intervalIntegral.integral_of_le (by norm_num),
          Measure.restrict_congr_set Ioc_ae_eq_Icc], integral_pow]
    norm_num
  have hint_01 : @inner ℝ _ _ x₀ x₁ = 1 / 2 := by
    have hae : (fun t ↦ @inner ℝ ℝ _ (x₀ t) (x₁ t)) =ᵐ[μ₀] fun t : ℝ ↦ t := by
      filter_upwards [hx₀_ae, hx₁_ae] with t h0 h1; simp [h0, h1]
    rw [L2.inner_def, integral_congr_ae hae,
      show ∫ t, t ∂μ₀ = ∫ t in (0 : ℝ)..1, t from by
        rw [intervalIntegral.integral_of_le (by norm_num),
          Measure.restrict_congr_set Ioc_ae_eq_Icc], integral_id]
    norm_num
  have hlin : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : @inner ℝ _ _ x₀ (∑ j : Fin 2, c j • x j) = 0 := by rw [hc, inner_zero_right]
    have h1 : @inner ℝ _ _ x₁ (∑ j : Fin 2, c j • x j) = 0 := by rw [hc, inner_zero_right]
    simp only [Fin.sum_univ_two, inner_add_right, inner_smul_right, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_self_eq_norm_sq, hint_00, hint_11,
      hint_01] at h0 h1
    rw [real_inner_comm, hint_01] at h1
    fin_cases i <;> dsimp <;> linarith
  have hdiff_sq : ‖x 0 - x 1‖ ^ 2 = 1 / 3 := by
    change ‖x₀ - x₁‖ ^ 2 = 1 / 3
    rw [norm_sub_sq_real x₀ x₁, hint_00, hint_01, hint_11]; norm_num
  have hdiff : ‖x 0 - x 1‖ = √(1 / 3) := by rw [← Real.sqrt_sq (norm_nonneg _), hdiff_sq]
  have hdiff_pos : 0 < ‖x 0 - x 1‖ := hdiff ▸ Real.sqrt_pos.mpr (by norm_num)
  have htop_pair : ∀ {q : ℝ≥0∞} (f₀ f₁ : Lp ℝ q μ₀), (f₀ : ℝ → ℝ) =ᵐ[μ₀] (fun _ ↦ 1) →
      (f₁ : ℝ → ℝ) =ᵐ[μ₀] (fun t ↦ t) →
      ∀ i : Fin 2, eLpNorm ((![f₀, f₁] i : ℝ → ℝ)) ⊤ μ₀ ≤ ENNReal.ofReal 1 := by
    intro q f₀ f₁ hf₀ hf₁ i
    fin_cases i
    · change eLpNorm (f₀ : ℝ → ℝ) ⊤ μ₀ ≤ ENNReal.ofReal 1
      rw [eLpNorm_congr_ae hf₀, eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne μ₀)]; simp
    · change eLpNorm (f₁ : ℝ → ℝ) ⊤ μ₀ ≤ ENNReal.ofReal 1
      rw [eLpNorm_congr_ae hf₁,
        eLpNorm_exponent_top (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ t) μ₀)]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_restrict_mem measurableSet_Icc).mono
        fun t ht ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht.1]; exact ENNReal.ofReal_le_ofReal ht.2
  have htop : ∀ i, eLpNorm (x i : ℝ → ℝ) ⊤ μ₀ ≤ ENNReal.ofReal 1 :=
    htop_pair x₀ x₁ hx₀_ae hx₁_ae
  have hball : ∀ i, x i ∈ Metric.closedBall (0 : Lp ℝ 2 μ₀) 1 := fun i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    fin_cases i
    · change ‖x₀‖ ≤ 1; nlinarith [hint_00, norm_nonneg x₀]
    · change ‖x₁‖ ≤ 1; nlinarith [hint_11, norm_nonneg x₁]
  obtain ⟨_, _, hhilb⟩ := exists_hilbert_epsIsometric
  obtain ⟨d₁, y₁, _, hdist₁⟩ := hhilb x hball (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hy₁_pos : 0 < ‖y₁ 0 - y₁ 1‖ := by
    have hlt : (1 / 2 : ℝ) < √(1 / 3) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [(hdist₁ 0 1).1, hdiff]
  let x'₀ : Lp ℝ (ENNReal.ofReal 2) μ₀ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let x'₁ : Lp ℝ (ENNReal.ofReal 2) μ₀ := (hbd_id (q := ENNReal.ofReal 2)).toLp (fun t ↦ t)
  let x' : Fin 2 → Lp ℝ (ENNReal.ofReal 2) μ₀ := ![x'₀, x'₁]
  have hx'top : ∀ i, eLpNorm (x' i : ℝ → ℝ) ⊤ μ₀ ≤ ENNReal.ofReal 1 :=
    htop_pair x'₀ x'₁ (memLp_const (1 : ℝ)).coeFn_toLp (hbd_id (q := ENNReal.ofReal 2)).coeFn_toLp
  have hx'_dist : ‖x' 0 - x' 1‖ = ‖x 0 - x 1‖ := by
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    have hae : (x'₀ - x'₁ : Lp ℝ (ENNReal.ofReal 2) μ₀) =ᵐ[μ₀]
        (x₀ - x₁ : Lp ℝ 2 μ₀) := by
      have hae' : (x'₀ - x'₁ : Lp ℝ _ μ₀) =ᵐ[μ₀] fun t : ℝ ↦ 1 - t :=
        (Lp.coeFn_sub x'₀ x'₁).trans ((memLp_const (1 : ℝ)).coeFn_toLp.sub
          (hbd_id (q := ENNReal.ofReal 2)).coeFn_toLp)
      have hae'' : (x₀ - x₁ : Lp ℝ 2 μ₀) =ᵐ[μ₀] fun t : ℝ ↦ 1 - t :=
        (Lp.coeFn_sub x₀ x₁).trans (hx₀_ae.sub hx₁_ae)
      exact hae'.trans hae''.symm
    change ‖x'₀ - x'₁‖ = ‖x₀ - x₁‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae]
    exact congrArg ENNReal.toReal (congrArg (eLpNorm (x₀ - x₁ : Lp ℝ 2 μ₀) · μ₀) h2)
  obtain ⟨d₂, y₂, hd₂, hdist₂⟩ := exists_lp_epsIsometric_of_eLpNorm_top_le 2 (by norm_num) μ₀ x'
    zero_le_one hx'top (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hy₂_pos : 0 < ‖y₂ 0 - y₂ 1‖ := by
    have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    have hpow_pos : 0 < ‖y₂ 0 - y₂ 1‖ ^ (2 : ℝ) := by
      have h := (hdist₂ 0 1).1
      rw [hx'_dist, hdiff, Real.rpow_two, Real.sq_sqrt (by norm_num)] at h
      linarith
    by_contra hle
    have h0 : ‖y₂ 0 - y₂ 1‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, Real.zero_rpow (by norm_num)] at hpow_pos
    exact lt_irrefl 0 hpow_pos
  refine ⟨hprob, x, hlin, hdiff, hdiff_pos, htop, hball,
    ⟨d₁, y₁, hy₁_pos, (hdist₁ 0 1).1, (hdist₁ 0 1).2⟩,
    ⟨d₂, y₂, ?_, hy₂_pos, ?_, ?_⟩⟩
  · simpa [show (2 : ℝ) * 2 = (4 : ℝ) by norm_num] using hd₂
  · simpa [hx'_dist] using (hdist₂ 0 1).1
  · simpa [hx'_dist] using (hdist₂ 0 1).2

end Papers.arxiv_2109_06602
