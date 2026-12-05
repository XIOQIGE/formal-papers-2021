module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W Symes, "Error bounds for extended
   source inversion applied to an acoustic transmission inverse problem", arXiv:2110.15494,
   https://arxiv.org/abs/2110.15494, DOI: https://doi.org/10.1088/1361-6420/ac8cac. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15494.Setup

/-!
# Full Waveform Inversion and Cycle-Skipping (`arXiv:2110.15494`)

Formalization of Section 3 of William W. Symes, *Error Bounds for Extended Source Inversion applied
to an Acoustic Transmission Inverse Problem* (`arXiv:2110.15494`), establishing:
- the Pythagorean separation identity for `‖F[m₁] w₁ - F[m₂] w₂‖²` when `|m₁ - m₂| r > 2λ`;
- the exact decoupled relative error formula `e[m, w; d] = (1 / 2) * (‖w‖² / ‖w_*‖² + 1)`
  under the full-record condition;
- the FWI cycle-skipping theorem showing that for any `m ∈ (mMin, mMax)` with `|m - m_*| r > 2λ`,
  `(m, 0)` is a local minimizer of `e` with `e[m, 0; d] = 1 / 2` and 100% relative RMS error.

## Main declarations

- `norm_forwardOp_sub_forwardOp_sq_of_disjoint`: orthogonal squared-norm separation identity
  `‖F[m₁] w₁ - F[m₂] w₂‖² = (4πr)⁻² (‖w₁‖² + ‖w₂‖²)`.
- `relError_eq_of_disjoint`: decoupled FWI objective formula
  `e[m, w; d] = (1 / 2) * (‖w‖² / ‖w_*‖² + 1)`.
- `fwi_cycle_skipping`: cycle-skipping theorem,
  including `IsLocalMin` on `ℝ × W_λ` and relative RMS error `1` (with `w_* ≠ 0` and `0 < r`
  ensuring `‖d‖ > 0`).
- `fwi_cycle_skipping_isLocalMinOn`: local-minimizer specialization on the slowness-wavelet
  domain `(mMin, mMax) × W_λ`.

## Source correspondence

`paper.ltx`:
- Lines 331–361:
  `norm_forwardOp_sub_forwardOp_sq_of_disjoint`, `relError_eq_of_disjoint`.
- Lines 318–329: `fwi_cycle_skipping`,
  `fwi_cycle_skipping_isLocalMinOn`.

## Formalization Notes

None. (`w_* ≠ 0` and `0 < r` are included as standing non-degeneracy assumptions ensuring
`d ≠ 0` in the relative error normalization.)
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15494

open MeasureTheory
open scoped InnerProductSpace
open Filter

private lemma norm_forwardOp_eq_of_mem {tMin tMax r mMin mMax lamMax lam m : ℝ}
    {w : Lp ℝ 2 (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hm : m ∈ Set.Ioo mMin mMax)
    (hw : w ∈ waveletSuppSubmodule lam) :
    ‖forwardOp tMin tMax r m w‖ = (4 * Real.pi * r)⁻¹ * ‖w‖ := by
  have h := norm_restrictedForwardOp_eq_of_fullRecordCondition hrec hr hlam hm ⟨w, hw⟩
  rwa [restrictedForwardOp_apply] at h

private lemma half_le_relError_of_sep {tMin tMax r mMin mMax lamMax lam mStar m' : ℝ}
    {wStar w' : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hlam : lam ∈ Set.Ioc 0 lamMax)
    (hr : 0 < r)
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam)
    (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar)
    (hw' : w' ∈ waveletSuppSubmodule lam)
    (hsep' : 2 * lam < |m' - mStar| * r) :
    1 / 2 ≤ relError tMin tMax r m' w' d := by
  have hsep'' : lam + lam < |(m' - mStar) * r| := by
    rw [abs_mul, abs_of_pos hr, ← two_mul]
    exact hsep'
  have horth : ⟪forwardOp tMin tMax r m' w', d⟫_ℝ = 0 := by
    rw [hd]
    exact inner_forwardOp_eq_zero_of_disjoint hw' hwStar hsep''
  have hsq : ‖forwardOp tMin tMax r m' w' - d‖ ^ 2 =
      ‖forwardOp tMin tMax r m' w'‖ ^ 2 + ‖d‖ ^ 2 := by
    rw [norm_sub_sq_real, horth]
    ring
  have hd_norm : ‖d‖ = (4 * Real.pi * r)⁻¹ * ‖wStar‖ := by
    rw [hd]
    exact norm_forwardOp_eq_of_mem hrec hr hlam hmStar hwStar
  have hd_pos : 0 < ‖d‖ := by
    rw [hd_norm]
    exact mul_pos (by positivity) (norm_pos_iff.mpr hwStar_ne)
  have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
  have hle : ‖d‖ ^ 2 ≤ ‖forwardOp tMin tMax r m' w'‖ ^ 2 + ‖d‖ ^ 2 :=
    le_add_of_nonneg_left (sq_nonneg _)
  rw [relError_def, hsq]
  calc
    (1 / 2 : ℝ) = (1 / 2) * ‖d‖ ^ 2 / ‖d‖ ^ 2 := by field_simp
    _ ≤ (1 / 2) * (‖forwardOp tMin tMax r m' w'‖ ^ 2 + ‖d‖ ^ 2) / ‖d‖ ^ 2 := by gcongr

/-- Under the full-record condition with `0 < r`, `lam ∈ (0, lamMax]`, `m₁, m₂ ∈ (mMin, mMax)`,
and wavelets `w₁, w₂ ∈ W_λ` satisfying `2 * lam < |m₁ - m₂| * r`, the forward images `F[m₁] w₁`
and `F[m₂] w₂` are orthogonal and satisfy `‖F[m₁] w₁ - F[m₂] w₂‖² = (4πr)⁻² (‖w₁‖² + ‖w₂‖²)`. -/
theorem norm_forwardOp_sub_forwardOp_sq_of_disjoint
    {tMin tMax r mMin mMax lamMax lam m₁ m₂ : ℝ}
    {w₁ w₂ : Lp ℝ 2 (volume : Measure ℝ)}
    (hw₁ : w₁ ∈ waveletSuppSubmodule lam)
    (hw₂ : w₂ ∈ waveletSuppSubmodule lam)
    (hsep : 2 * lam < |m₁ - m₂| * r)
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r)
    (hlam : lam ∈ Set.Ioc 0 lamMax)
    (hm₁ : m₁ ∈ Set.Ioo mMin mMax)
    (hm₂ : m₂ ∈ Set.Ioo mMin mMax) :
    ‖forwardOp tMin tMax r m₁ w₁ - forwardOp tMin tMax r m₂ w₂‖ ^ 2 =
      (4 * Real.pi * r)⁻¹ ^ 2 * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) := by
  have hsep' : lam + lam < |(m₁ - m₂) * r| := by
    rw [abs_mul, abs_of_pos hr, ← two_mul]
    exact hsep
  have horth : ⟪forwardOp tMin tMax r m₁ w₁, forwardOp tMin tMax r m₂ w₂⟫_ℝ = 0 :=
    inner_forwardOp_eq_zero_of_disjoint hw₁ hw₂ hsep'
  have hnorm₁ : ‖forwardOp tMin tMax r m₁ w₁‖ = (4 * Real.pi * r)⁻¹ * ‖w₁‖ :=
    norm_forwardOp_eq_of_mem hrec hr hlam hm₁ hw₁
  have hnorm₂ : ‖forwardOp tMin tMax r m₂ w₂‖ = (4 * Real.pi * r)⁻¹ * ‖w₂‖ :=
    norm_forwardOp_eq_of_mem hrec hr hlam hm₂ hw₂
  rw [norm_sub_sq_real, horth, hnorm₁, hnorm₂]
  ring

/-- Under the full-record condition with `0 < r`, `lam ∈ (0, lamMax]`, `m, mStar ∈ (mMin, mMax)`,
`w, wStar ∈ W_λ`, `wStar ≠ 0`, `d = F[mStar] wStar`, and `2 * lam < |m - mStar| * r`, the relative
mean-square error satisfies `e[m, w; d] = (1 / 2) * (‖w‖² / ‖wStar‖² + 1)`. -/
theorem relError_eq_of_disjoint
    {tMin tMax r mMin mMax lamMax lam mStar m : ℝ}
    {wStar w : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hlam : lam ∈ Set.Ioc 0 lamMax)
    (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Ioo mMin mMax)
    (hr : 0 < r)
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam)
    (hwStar_ne : wStar ≠ 0)
    (hw : w ∈ waveletSuppSubmodule lam)
    (hd : d = forwardOp tMin tMax r mStar wStar)
    (hsep : 2 * lam < |m - mStar| * r) :
    relError tMin tMax r m w d = (1 / 2) * (‖w‖ ^ 2 / ‖wStar‖ ^ 2 + 1) := by
  have hd_norm : ‖forwardOp tMin tMax r mStar wStar‖ = (4 * Real.pi * r)⁻¹ * ‖wStar‖ :=
    norm_forwardOp_eq_of_mem hrec hr hlam hmStar hwStar
  have hdiff_sq := norm_forwardOp_sub_forwardOp_sq_of_disjoint hw hwStar hsep hrec hr hlam hm hmStar
  have hwStar_norm_ne : ‖wStar‖ ≠ 0 := norm_ne_zero_iff.mpr hwStar_ne
  have hinv_ne : (4 * Real.pi * r)⁻¹ ≠ 0 := by positivity
  rw [relError_def, hd, hdiff_sq, hd_norm]
  field_simp

/-- Cycle-skipping theorem, repaired with `wStar ≠ 0`
and `0 < r`: under the full-record condition for noise-free data `d = F[mStar] wStar` with
`lam ∈ (0, lamMax]`, `m, mStar ∈ (mMin, mMax)`, `wStar ∈ W_λ`, `wStar ≠ 0`, and
`2 * lam < |m - mStar| * r`, the zero wavelet minimizes `w ↦ e[m, w; d]` over `W_λ` with minimum
value `1 / 2`, `(m, 0)` is a local minimizer of `e` on `ℝ × W_λ`, and the relative RMS error
`‖F[m] 0 - d‖ / ‖d‖` equals `1`. -/
theorem fwi_cycle_skipping
    {tMin tMax r mMin mMax lamMax lam mStar m : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Ioo mMin mMax)
    (hlam : lam ∈ Set.Ioc 0 lamMax)
    (hr : 0 < r)
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam)
    (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar)
    (hsep : 2 * lam < |m - mStar| * r) :
    relError tMin tMax r m 0 d = 1 / 2 ∧
      (∀ w ∈ waveletSuppSubmodule lam,
        relError tMin tMax r m 0 d ≤ relError tMin tMax r m w d) ∧
      sInf ((fun w : waveletSuppSubmodule lam ↦ relError tMin tMax r m w d) '' Set.univ) =
        1 / 2 ∧
      IsLocalMin (fun p : ℝ × waveletSuppSubmodule lam ↦ relError tMin tMax r p.1 p.2 d)
        (m, 0) ∧
      ‖forwardOp tMin tMax r m 0 - d‖ / ‖d‖ = 1 := by
  have hzero : relError tMin tMax r m 0 d = 1 / 2 := by
    have h := relError_eq_of_disjoint hlam hmStar hm hr hrec hwStar hwStar_ne
      (waveletSuppSubmodule lam).zero_mem hd hsep
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_add, mul_one] using h
  have hmin : ∀ w ∈ waveletSuppSubmodule lam,
      relError tMin tMax r m 0 d ≤ relError tMin tMax r m w d := by
    intro w hw
    rw [hzero, relError_eq_of_disjoint hlam hmStar hm hr hrec hwStar hwStar_ne hw hd hsep]
    have hnn : 0 ≤ ‖w‖ ^ 2 / ‖wStar‖ ^ 2 := by positivity
    linarith
  have hsInf :
      sInf ((fun w : waveletSuppSubmodule lam ↦ relError tMin tMax r m w d) '' Set.univ) =
        1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ?_
      · rintro _ ⟨w, -, rfl⟩
        exact relError_nonneg tMin tMax r m w d
      · refine ⟨0, Set.mem_univ _, ?_⟩
        simpa only [Submodule.coe_zero] using hzero
    · refine le_csInf ⟨_, ⟨0, Set.mem_univ _, rfl⟩⟩ ?_
      rintro _ ⟨w, -, rfl⟩
      rw [← hzero]
      exact hmin w w.2
  have hloc :
      IsLocalMin (fun p : ℝ × waveletSuppSubmodule lam ↦ relError tMin tMax r p.1 p.2 d)
        (m, 0) := by
    let delta : ℝ := (|m - mStar| * r - 2 * lam) / r
    have hdelta : 0 < delta := div_pos (sub_pos.mpr hsep) hr
    have hnhds : Metric.ball m delta ×ˢ (Set.univ : Set (waveletSuppSubmodule lam)) ∈
        nhds (m, (0 : waveletSuppSubmodule lam)) :=
      (Metric.isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨Metric.mem_ball_self hdelta, Set.mem_univ _⟩
    refine Filter.eventually_of_mem hnhds fun p hp ↦ ?_
    have hdist : |p.1 - m| < delta := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hp.1
    have hmul : |p.1 - m| * r < |m - mStar| * r - 2 * lam := by
      calc
        |p.1 - m| * r < delta * r := mul_lt_mul_of_pos_right hdist hr
        _ = |m - mStar| * r - 2 * lam := by simp only [delta, div_mul_cancel₀ _ hr.ne']
    have htri : |m - mStar| * r ≤ |p.1 - m| * r + |p.1 - mStar| * r := by
      calc
        |m - mStar| * r ≤ (|m - p.1| + |p.1 - mStar|) * r :=
          mul_le_mul_of_nonneg_right (abs_sub_le m p.1 mStar) hr.le
        _ = |p.1 - m| * r + |p.1 - mStar| * r := by rw [abs_sub_comm m p.1, add_mul]
    have hsep' : 2 * lam < |p.1 - mStar| * r := by linarith
    simpa only [Submodule.coe_zero, hzero] using
      half_le_relError_of_sep hmStar hlam hr hrec hwStar hwStar_ne hd p.2.2 hsep'
  have hrms : ‖forwardOp tMin tMax r m 0 - d‖ / ‖d‖ = 1 := by
    have hd_norm : ‖d‖ = (4 * Real.pi * r)⁻¹ * ‖wStar‖ := by
      rw [hd]
      exact norm_forwardOp_eq_of_mem hrec hr hlam hmStar hwStar
    have hd_pos : 0 < ‖d‖ := by
      rw [hd_norm]
      exact mul_pos (by positivity) (norm_pos_iff.mpr hwStar_ne)
    rw [map_zero, zero_sub, norm_neg, div_self hd_pos.ne']
  exact ⟨hzero, hmin, hsInf, hloc, hrms⟩

/-- Specialization of the cycle-skipping local minimizer conclusion to the slowness-wavelet
domain `(mMin, mMax) × W_λ`. -/
theorem fwi_cycle_skipping_isLocalMinOn
    {tMin tMax r mMin mMax lamMax lam mStar m : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Ioo mMin mMax)
    (hlam : lam ∈ Set.Ioc 0 lamMax)
    (hr : 0 < r)
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hwStar : wStar ∈ waveletSuppSubmodule lam)
    (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar)
    (hsep : 2 * lam < |m - mStar| * r) :
    IsLocalMinOn (fun p : ℝ × waveletSuppSubmodule lam ↦ relError tMin tMax r p.1 p.2 d)
      (Set.Ioo mMin mMax ×ˢ Set.univ) (m, 0) :=
  (fwi_cycle_skipping hmStar hm hlam hr hrec hwStar hwStar_ne hd hsep).2.2.2.1.isLocalMinOn _

end Papers.arxiv_2110_15494

end
