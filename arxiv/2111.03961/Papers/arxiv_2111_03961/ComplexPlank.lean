module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Ortega-Moreno, "The complex plank
   problem, revisited", arXiv:2111.03961 (v2), https://arxiv.org/abs/2111.03961. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2111_03961.Maximizers

import PaperLib.Geometry.Complex.KobayashiHyperbolicity

/-!
# Ball's Complex Plank Theorem via Ortega-Moreno's Subharmonic Proof

Formalization (under standard Lean axioms) completing Oscar Ortega-Moreno's *The complex plank
problem, revisited*
(`arXiv:2111.03961`, `main.tex`) over
`Papers.arxiv_2111_03961.Maximizers` and `PaperLib.Geometry.Complex.KobayashiHyperbolicity`
(without importing Layer 3's polynomial proof of Ball's complex plank theorem):

1. **Weighted maximizer lower bound (`main.tex`, lines 90, 98–102)**:
   `InnerProductSpace.le_norm_inner_of_isMaxOn_prod_norm_inner_rpow` via Ortega-Moreno's
   subharmonic maximum principle applied on a perforated disc around the zero locus.
2. **Sphere compactness and equal-weight complex plank theorem (`main.tex`, line 66)**:
   `InnerProductSpace.exists_isMaxOn_prod_norm_inner_rpow_of_finiteDimensional`,
   `InnerProductSpace.exists_isMaxOn_prod_norm_inner_of_finiteDimensional`, and
   `InnerProductSpace.exists_unit_norm_forall_inv_sqrt_le_norm_inner`.
3. **Ball's complex plank theorem, covering form, and optimality (`main.tex`, lines 39, 55)**:
   `InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_eq_one`,
   `EuclideanSpace.exists_unit_norm_forall_le_norm_inner_complex`,
   `InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_le_one`,
   `InnerProductSpace.exists_unit_norm_forall_lt_norm_inner_of_sum_sq_lt_one`,
   `InnerProductSpace.one_le_sum_sq_of_closedCovers_closedBall_via_max`,
   `InnerProductSpace.one_le_sum_sq_div_norm_of_closedCovers_closedBall`,
   `EuclideanSpace.closedCovers_closedBall_orthonormal_complex`, and
   `EuclideanSpace.not_exists_unit_norm_orthonormal_gt_one`.
4. **Joint intended-domain non-vacuity witnesses**:
   `InnerProductSpace.exists_complexPlank_nonOrthogonal_finThree` on $\mathbb{C}^2$ with
   non-orthogonal imaginary directions and zero weight, and
   `InnerProductSpace.exists_complexPlank_closedCovers_l2` on the infinite-dimensional complex
   Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

- `InnerProductSpace.le_norm_inner_of_isMaxOn_prod_norm_inner_rpow`
- `InnerProductSpace.exists_isMaxOn_prod_norm_inner_rpow_of_finiteDimensional`
- `InnerProductSpace.exists_isMaxOn_prod_norm_inner_of_finiteDimensional`
- `InnerProductSpace.exists_unit_norm_forall_inv_sqrt_le_norm_inner`
- `InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_eq_one`
- `EuclideanSpace.exists_unit_norm_forall_le_norm_inner_complex`
- `InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_le_one`
- `InnerProductSpace.exists_unit_norm_forall_lt_norm_inner_of_sum_sq_lt_one`
- `InnerProductSpace.one_le_sum_sq_of_closedCovers_closedBall_via_max`
- `InnerProductSpace.one_le_sum_sq_div_norm_of_closedCovers_closedBall`
- `EuclideanSpace.closedCovers_closedBall_orthonormal_complex`
- `EuclideanSpace.not_exists_unit_norm_orthonormal_gt_one`
- `InnerProductSpace.exists_complexPlank_nonOrthogonal_finThree`
- `InnerProductSpace.exists_complexPlank_closedCovers_l2`

## Source correspondence

Source: `main.tex`:
- Compactness remark on the unit sphere in $\mathbb{C}^d$ (`line 66`):
  `InnerProductSpace.exists_isMaxOn_prod_norm_inner_rpow_of_finiteDimensional`,
  `InnerProductSpace.exists_isMaxOn_prod_norm_inner_of_finiteDimensional`,
  `InnerProductSpace.exists_unit_norm_forall_inv_sqrt_le_norm_inner`.
- Weighted maximizer lower bound via the subharmonic maximum principle (`lines 90, 98–102`):
  `InnerProductSpace.le_norm_inner_of_isMaxOn_prod_norm_inner_rpow`.
- Abstract (`line 39`, Ball's complex plank theorem in $\mathbb{C}^d$):
  `EuclideanSpace.exists_unit_norm_forall_le_norm_inner_complex`,
  `InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_eq_one`,
  `InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_le_one`.
- Origin-symmetric covering condition and optimality (`line 55`):
  `InnerProductSpace.exists_unit_norm_forall_lt_norm_inner_of_sum_sq_lt_one`,
  `InnerProductSpace.one_le_sum_sq_of_closedCovers_closedBall_via_max`,
  `InnerProductSpace.one_le_sum_sq_div_norm_of_closedCovers_closedBall`,
  `EuclideanSpace.closedCovers_closedBall_orthonormal_complex`,
  `EuclideanSpace.not_exists_unit_norm_orthonormal_gt_one`.
-/

@[expose] public section

open Metric Set Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2111_03961

/-! ### 1. Weighted maximizer lower bound via subharmonicity -/

section SubharmonicWeightedMaximizer

private lemma isLocSubMeanValue_mono_open {u : ℂ → ℝ} {U V : Set ℂ}
    (hV : Complex.IsLocSubMeanValue u V) (hU : IsOpen U) (hUV : U ⊆ V) :
    Complex.IsLocSubMeanValue u U := by
  rw [Complex.isLocSubMeanValue_iff] at hV ⊢
  intro z hz
  obtain ⟨δ, hδ, -, havg⟩ := hV z (hUV hz)
  obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp hU z hz
  exact ⟨min δ (δ' / 2), lt_min hδ (half_pos hδ'),
    (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ'))).trans hsub',
    fun r hr ↦ havg r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩⟩

private lemma isLocSubMeanValue_congr_open {u v : ℂ → ℝ} {U : Set ℂ}
    (hu : Complex.IsLocSubMeanValue u U) (huv : ∀ z ∈ U, u z = v z) :
    Complex.IsLocSubMeanValue v U := by
  rw [Complex.isLocSubMeanValue_iff] at hu ⊢
  intro z hz
  obtain ⟨δ, hδ, hsub, havg⟩ := hu z hz
  refine ⟨δ, hδ, hsub, fun r hr ↦ ?_⟩
  rw [← huv z hz]
  refine (havg r hr).trans_eq (congrArg ((2 * Real.pi)⁻¹ * ·)
    (intervalIntegral.integral_congr fun θ _ ↦ huv _ (hsub ?_)))
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.1.le, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr.2.le

private lemma hasDerivAt_log_norm_sq_ray (c : ℂ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (‖(1 : ℂ) + (s : ℂ) * c‖ ^ 2)) (2 * c.re) 0 := by
  have hsq : ∀ s : ℝ, ‖(1 : ℂ) + (s : ℂ) * c‖ ^ 2 =
      (1 + s * c.re) ^ 2 + (s * c.im) ^ 2 := fun s ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      add_zero, zero_add]
    ring
  simp_rw [hsq]
  have hre : HasDerivAt (fun s : ℝ ↦ (1 + s * c.re) ^ 2) (2 * c.re) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const c.re).const_add 1
    simpa using h1.fun_pow 2
  have him : HasDerivAt (fun s : ℝ ↦ (s * c.im) ^ 2) 0 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).mul_const c.im
    simpa using h1.fun_pow 2
  have hsum : HasDerivAt (fun s : ℝ ↦ (1 + s * c.re) ^ 2 + (s * c.im) ^ 2) (2 * c.re) 0 := by
    simpa using hre.fun_add him
  simpa using hsum.log (by norm_num)

private lemma hasDerivAt_sum_weighted_log_ray {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {v : Fin n → H} {u : H} (k : Fin n)
    (hvk_norm : ‖v k‖ = 1) (hinner_ne : ∀ j, ⟪v j, u⟫_ℂ ≠ 0) {t : Fin n → ℝ}
    (hlag : u = ∑ j, (((t j ^ 2 : ℝ) : ℂ) / ⟪u, v j⟫_ℂ) • v j) :
    HasDerivAt
      (fun s : ℝ ↦
        ∑ j ∈ Finset.univ.erase k,
          t j ^ 2 * Real.log ‖⟪v j, (((-s : ℝ) : ℂ) * ⟪v k, u⟫_ℂ) • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ‖)
      (t k ^ 2 - ‖⟪v k, u⟫_ℂ‖ ^ 2) 0 := by
  let α : ℂ := ⟪v k, u⟫_ℂ
  have hα_ne : α ≠ 0 := hinner_ne k
  let c : Fin n → ℂ := fun j ↦ (-α) * (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ)
  have hfactor : ∀ j ∈ Finset.univ.erase k,
      HasDerivAt
        (fun s : ℝ ↦
          t j ^ 2 * Real.log ‖⟪v j, (((-s : ℝ) : ℂ) * α) • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ‖)
        (t j ^ 2 * (c j).re) 0 := fun j _ ↦ by
    have heq : (fun s : ℝ ↦
        t j ^ 2 * Real.log ‖⟪v j, (((-s : ℝ) : ℂ) * α) • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ‖) =
        fun s : ℝ ↦ (t j ^ 2 / 2) * Real.log (‖(1 : ℂ) + (s : ℂ) * c j‖ ^ 2) := by
      ext s
      have harg : ⟪v j, (((-s : ℝ) : ℂ) * α) • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ =
          (1 : ℂ) + (s : ℂ) * c j := by
        simp only [inner_add_right, inner_smul_right, c]
        rw [add_div, div_self (hinner_ne j)]
        push_cast
        ring
      rw [harg, Real.log_pow]
      ring
    rw [heq]
    have hd := (hasDerivAt_log_norm_sq_ray (c j)).const_mul (t j ^ 2 / 2)
    convert hd using 1
    ring
  have hsum_deriv := HasDerivAt.fun_sum hfactor
  have hlag_inner : ⟪u, v k⟫_ℂ = ∑ j, (t j ^ 2 : ℂ) * (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ) := by
    conv_lhs => rw [hlag]
    simp only [sum_inner, inner_smul_left, starRingEnd_apply, star_div₀]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ht_conj : star ((t j ^ 2 : ℝ) : ℂ) = (t j ^ 2 : ℂ) := by simp
    have hconj : star ⟪u, v j⟫_ℂ = ⟪v j, u⟫_ℂ := inner_conj_symm _ _
    rw [ht_conj, hconj]
    ring
  have hall_sum : ∑ j, (t j ^ 2 : ℂ) * c j = -((‖α‖ ^ 2 : ℝ) : ℂ) := by
    have hmc : (-α) * ⟪u, v k⟫_ℂ = -((‖α‖ ^ 2 : ℝ) : ℂ) := by
      have hst : ⟪u, v k⟫_ℂ = star α := by rw [← inner_conj_symm]; rfl
      have hsq : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hst, neg_mul, hsq]
    calc ∑ j, (t j ^ 2 : ℂ) * c j
        = ∑ j, (-α) * ((t j ^ 2 : ℂ) * (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [c]; ring
      _ = (-α) * ∑ j, (t j ^ 2 : ℂ) * (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ) := (Finset.mul_sum ..).symm
      _ = (-α) * ⟪u, v k⟫_ℂ := by rw [← hlag_inner]
      _ = -((‖α‖ ^ 2 : ℝ) : ℂ) := hmc
  have hck : (t k ^ 2 : ℂ) * c k = -((t k ^ 2 : ℝ) : ℂ) := by
    have hkk : ⟪v k, v k⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hvk_norm]; simp
    dsimp only [c]
    rw [hkk]
    change (t k ^ 2 : ℂ) * (-α * (1 / α)) = -((t k ^ 2 : ℝ) : ℂ)
    field_simp [hα_ne]
    push_cast
    ring
  have herase_sum : ∑ j ∈ Finset.univ.erase k, (t j ^ 2 : ℂ) * c j =
      ((t k ^ 2 - ‖α‖ ^ 2 : ℝ) : ℂ) := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun j ↦ (t j ^ 2 : ℂ) * c j) (Finset.mem_univ k)
    rw [hall_sum, hck] at hadd
    have hsub := eq_sub_of_add_eq' hadd
    rw [hsub]
    push_cast
    ring
  have hre : ∑ j ∈ Finset.univ.erase k, t j ^ 2 * (c j).re = t k ^ 2 - ‖α‖ ^ 2 := by
    have hcongr := congrArg Complex.re herase_sum
    rw [Complex.re_sum, Complex.ofReal_re] at hcongr
    simp_rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hcongr
    exact hcongr
  rw [hre] at hsum_deriv
  exact hsum_deriv

private lemma exists_radius_prod_lt_one_avoiding (Z : Finset ℂ) {p : ℂ → ℝ} (hp_cont : Continuous p)
    (hp_zero : ∀ w ∈ Z, p w = 0) {z₀ : ℂ} (hz₀ : z₀ ∉ (Z : Set ℂ)) :
    ∃ δ > 0, (∀ w ∈ Z, ∀ ζ ∈ Metric.closedBall w δ, p ζ < 1) ∧
      (∀ w ∈ Z, z₀ ∉ Metric.ball w δ) := by
  classical
  rcases Z.eq_empty_or_nonempty with hZe | hZne
  · exact ⟨1, zero_lt_one, fun w hw ↦ by simp [hZe] at hw, fun w hw ↦ by simp [hZe] at hw⟩
  · have hw_rad : ∀ w ∈ Z, ∃ rw > 0, (∀ ζ ∈ Metric.closedBall w rw, p ζ < 1) ∧
        z₀ ∉ Metric.ball w rw := by
      intro w hw
      have hlt1 : p w < 1 := by rw [hp_zero w hw]; exact zero_lt_one
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
        (hp_cont.continuousAt.eventually (Iio_mem_nhds hlt1))
      have hdist_pos : 0 < dist z₀ w := dist_pos.mpr fun h ↦ hz₀ (h ▸ hw)
      let rw : ℝ := min (ε / 2) (dist z₀ w / 2)
      refine ⟨rw, lt_min (half_pos hε) (half_pos hdist_pos), fun ζ hζ ↦ hball ?_, fun hz ↦ ?_⟩
      · exact lt_of_le_of_lt (Metric.mem_closedBall.mp hζ)
          ((min_le_left _ _).trans_lt (half_lt_self hε))
      · have h1 := Metric.mem_ball.mp hz
        have h2 : dist z₀ w < dist z₀ w / 2 := h1.trans_le (min_le_right _ _)
        linarith
    choose rMap hr_pos hr_lt1 hr_z0 using fun w (hw : w ∈ Z) ↦ hw_rad w hw
    let rExt : ℂ → ℝ := fun w ↦ if hw : w ∈ Z then rMap w hw else 1
    obtain ⟨w₀, hw₀, hw₀_min⟩ := Z.exists_min_image rExt hZne
    have hδpos : 0 < rExt w₀ := by simp only [rExt, hw₀, ↓reduceDIte]; exact hr_pos w₀ hw₀
    refine ⟨rExt w₀, hδpos, fun w hw ζ hζ ↦ ?_, fun w hw hz ↦ ?_⟩
    · have hle : rExt w₀ ≤ rMap w hw := by simpa [rExt, hw] using hw₀_min w hw
      exact hr_lt1 w hw ζ (Metric.closedBall_subset_closedBall hle hζ)
    · have hle : rExt w₀ ≤ rMap w hw := by simpa [rExt, hw] using hw₀_min w hw
      exact hr_z0 w hw (Metric.ball_subset_ball hle hz)

private lemma isLocSubMeanValue_weight_log_affine {c : ℝ} (hc : 0 ≤ c) (a b : ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hne : ∀ z ∈ U, a * z + b ≠ 0) :
    Complex.IsLocSubMeanValue (fun z ↦ c * Real.log ‖a * z + b‖) U := by
  by_cases ha : a = 0
  · subst ha
    have h0 : ∀ z : ℂ, c * Real.log ‖0 * z + b‖ = c * Real.log ‖b‖ := fun _ ↦ by simp
    simpa [h0] using Complex.isLocSubMeanValue_const (c * Real.log ‖b‖) hU
  · let w₀ : ℂ := -(b / a)
    have hsub_compl : U ⊆ ({w₀} : Set ℂ)ᶜ := fun z hz hzeq ↦ by
      have h0 : a * z + b = 0 := by
        rw [Set.mem_singleton_iff.mp hzeq]
        simp only [w₀, mul_neg]
        rw [mul_div_cancel₀ _ ha, neg_add_cancel]
      exact hne z hz h0
    have hsmul : Complex.IsLocSubMeanValue (fun z ↦ c * Real.log ‖z - w₀‖) U :=
      isLocSubMeanValue_mono_open
        ((Complex.isLocSubMeanValue_log_norm_sub w₀).const_smul hc) hU hsub_compl
    have hadd := hsmul.add
      (Complex.isLocSubMeanValue_const (c * Real.log ‖a‖) hU)
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.log (continuous_id.sub continuous_const).norm.continuousOn
          fun z hz ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hsub_compl hz))))
      continuousOn_const
    refine isLocSubMeanValue_congr_open hadd fun z hz ↦ ?_
    have hz_ne : z - w₀ ≠ 0 := sub_ne_zero.mpr (hsub_compl hz)
    have hfac : a * z + b = a * (z - w₀) := by simp only [w₀]; field_simp [ha]; ring
    rw [hfac, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hz_ne)]
    change c * Real.log ‖z - w₀‖ + c * Real.log ‖a‖ = c * (Real.log ‖a‖ + Real.log ‖z - w₀‖)
    ring

private lemma mem_sphere_or_closedBall_of_frontier_diff_holes (α : ℂ) (Z : Finset ℂ) (δ : ℝ)
    {ζ : ℂ} (hζ : ζ ∈ frontier (Metric.closedBall (-α) ‖α‖ \ ⋃ w ∈ Z, Metric.ball w δ))
    (hζ_in : ζ ∈ Metric.closedBall (-α) ‖α‖ \ ⋃ w ∈ Z, Metric.ball w δ) :
    ζ ∈ Metric.sphere (-α) ‖α‖ ∨ ∃ w ∈ Z, ζ ∈ Metric.closedBall w δ := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hnot_sp, hnot_cb⟩
  let U : Set ℂ := Metric.ball (-α) ‖α‖ ∩ ⋂ w ∈ Z, (Metric.closedBall w δ)ᶜ
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun _ _ ↦ isClosed_closedBall.isOpen_compl)
  have hU_sub : U ⊆ Metric.closedBall (-α) ‖α‖ \ ⋃ w ∈ Z, Metric.ball w δ := fun ξ hξ ↦ by
    refine ⟨Metric.ball_subset_closedBall hξ.1, fun hhole ↦ ?_⟩
    obtain ⟨w, hw, hwb⟩ := Set.mem_iUnion₂.mp hhole
    exact (Set.mem_iInter₂.mp hξ.2 w hw) (Metric.ball_subset_closedBall hwb)
  have hζ_ball : ζ ∈ Metric.ball (-α) ‖α‖ :=
    lt_of_le_of_ne (Metric.mem_closedBall.mp hζ_in.1) fun hdist ↦
      hnot_sp (Metric.mem_sphere.mpr hdist)
  have hζ_U : ζ ∈ U := ⟨hζ_ball, Set.mem_iInter₂.mpr fun w hw ↦ hnot_cb w hw⟩
  exact hζ.2 (interior_maximal hU_sub hU_open hζ_U)

private lemma exists_mem_ball_weighted_log_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {v : Fin n → H} {u : H} (k : Fin n) (hvk_norm : ‖v k‖ = 1)
    (hinner_ne : ∀ j, ⟪v j, u⟫_ℂ ≠ 0) {t : Fin n → ℝ} (hlt : ‖⟪v k, u⟫_ℂ‖ < t k)
    (hlag : u = ∑ j, (((t j ^ 2 : ℝ) : ℂ) / ⟪u, v j⟫_ℂ) • v j) :
    ∃ z₀ ∈ Metric.ball (-⟪v k, u⟫_ℂ) ‖⟪v k, u⟫_ℂ‖,
      0 < (∑ j ∈ Finset.univ.erase k,
        t j ^ 2 * Real.log ‖⟪v j, z₀ • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ‖) ∧
      ∀ j ∈ Finset.univ.erase k, ⟪v j, z₀ • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ ≠ 0 := by
  let α : ℂ := ⟪v k, u⟫_ℂ
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr (hinner_ne k)
  let g : Fin n → ℂ → ℂ := fun j z ↦ ⟪v j, z • v k + u⟫_ℂ / ⟪v j, u⟫_ℂ
  let L : ℂ → ℝ := fun z ↦ ∑ j ∈ Finset.univ.erase k, t j ^ 2 * Real.log ‖g j z‖
  let z_ray : ℝ → ℂ := fun s ↦ ((-s : ℝ) : ℂ) * α
  have hL0 : L (z_ray 0) = 0 := by
    simp only [L, z_ray, neg_zero, Complex.ofReal_zero, zero_mul, g, zero_smul, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [div_self (hinner_ne j), norm_one, Real.log_one, mul_zero]
  have hL_deriv : HasDerivAt (fun s : ℝ ↦ L (z_ray s)) (t k ^ 2 - ‖α‖ ^ 2) 0 :=
    hasDerivAt_sum_weighted_log_ray k hvk_norm hinner_ne hlag
  have hderiv_pos : 0 < t k ^ 2 - ‖α‖ ^ 2 := by
    have hsq_lt : ‖α‖ ^ 2 < t k ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg α) two_ne_zero
    linarith
  have hev_slope : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s⁻¹ * (L (z_ray s) - L (z_ray 0)) := by
    simpa only [zero_add, smul_eq_mul] using
      hL_deriv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hderiv_pos)
  have hev_lt1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hev_g_ne : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.univ.erase k, g j (z_ray s) ≠ 0 := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j ∈ Finset.univ.erase k
    · have hcont : Continuous fun s : ℝ ↦ g j (z_ray s) := by fun_prop
      have hg0 : g j (z_ray 0) ≠ 0 := by simp [g, z_ray, div_self (hinner_ne j)]
      exact nhdsWithin_le_nhds
        (Filter.Eventually.mono (hcont.continuousAt.eventually_ne hg0) fun _ hs _ ↦ hs)
    · exact Eventually.of_forall fun _ hj' ↦ absurd hj' hj
  obtain ⟨s, hs_slope, hs_lt1, hs_gne, hs_pos⟩ :=
    (hev_slope.and (hev_lt1.and (hev_g_ne.and self_mem_nhdsWithin))).exists
  change 0 < s at hs_pos
  refine ⟨z_ray s, ?_, ?_, hs_gne⟩
  · rw [mem_ball_iff_norm, sub_neg_eq_add]
    have hadd : z_ray s + α = ((1 - s : ℝ) : ℂ) * α := by simp only [z_ray]; push_cast; ring
    rw [hadd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hs_lt1).le]
    exact mul_lt_of_lt_one_left hα_pos (sub_lt_self 1 hs_pos)
  · have hmul := mul_pos hs_pos hs_slope
    rwa [mul_inv_cancel_left₀ hs_pos.ne', hL0, sub_zero] at hmul

/-- **Weighted maximizer lower bound (Ortega-Moreno)**: if `v : Fin n → H` are unit vectors in a
complex inner product space `H`, `t : Fin n → ℝ` are positive weights satisfying
`∑ k, t k ^ 2 = 1`, and `u ∈ Metric.sphere (0 : H) 1` maximizes
`w ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖ ^ (t k ^ 2)` on `Metric.sphere (0 : H) 1`, then `t k ≤ ‖⟪v k, u⟫_ℂ‖`
for every `k`. -/
theorem InnerProductSpace.le_norm_inner_of_isMaxOn_prod_norm_inner_rpow {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {v : Fin n → H}
    (hv : ∀ k, ‖v k‖ = 1) {t : Fin n → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_sum : ∑ k, t k ^ 2 = 1) {u : H} (hu : u ∈ Metric.sphere (0 : H) 1)
    (hmax : IsMaxOn (fun w : H ↦ ∏ k, ‖⟪v k, w⟫_ℂ‖ ^ (t k ^ 2)) (Metric.sphere (0 : H) 1) u) :
    ∀ k, t k ≤ ‖⟪v k, u⟫_ℂ‖ := by
  classical
  intro k
  by_contra hlt
  push Not at hlt
  have hu_norm : ‖u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hu
  have hinner_ne : ∀ j, ⟪v j, u⟫_ℂ ≠ 0 :=
    InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner_rpow hv
      (fun j ↦ sq_pos_of_pos (ht_pos j)) hmax
  have hlag := InnerProductSpace.eq_weighted_sum_of_isMaxOn_prod_norm_inner_rpow hv ht_pos ht_sum
    hu hmax
  let α : ℂ := ⟪v k, u⟫_ℂ
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr (hinner_ne k)
  let u_z : ℂ → H := fun z ↦ z • v k + u
  have hu_z_sq : ∀ z : ℂ, ‖u_z z‖ ^ 2 = ‖z + α‖ ^ 2 - ‖α‖ ^ 2 + 1 := fun z ↦ by
    have h1 := norm_add_sq (𝕜 := ℂ) (z • v k) u
    have h2 := norm_add_sq (𝕜 := ℂ) (z • (1 : ℂ)) α
    have hre : RCLike.re ⟪z • v k, u⟫_ℂ = RCLike.re ⟪z • (1 : ℂ), α⟫_ℂ := by
      simp [inner_smul_left, α]
      ring
    simp only [norm_smul, hv k, mul_one, hu_norm, one_pow, norm_one] at h1 h2
    rw [smul_eq_mul, mul_one] at h2 hre
    change ‖z • v k + u‖ ^ 2 = _ at h1
    linarith
  have hC_sphere : ∀ z ∈ Metric.sphere (-α) ‖α‖, u_z z ∈ Metric.sphere (0 : H) 1 := by
    intro z hz
    rw [mem_sphere_iff_norm, sub_neg_eq_add] at hz
    have hsq : ‖u_z z‖ ^ 2 = 1 := by rw [hu_z_sq, hz]; ring
    rw [mem_sphere_zero_iff_norm]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (u_z z)])
  have hvk_uz : ∀ z : ℂ, ⟪v k, u_z z⟫_ℂ = z + α := fun z ↦ by
    simp only [u_z, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv k]
    simp [α]
  let g : Fin n → ℂ → ℂ := fun j z ↦ ⟪v j, u_z z⟫_ℂ / ⟪v j, u⟫_ℂ
  let p : ℂ → ℝ := fun z ↦ ∏ j ∈ Finset.univ.erase k, ‖g j z‖ ^ (t j ^ 2)
  let L : ℂ → ℝ := fun z ↦ ∑ j ∈ Finset.univ.erase k, t j ^ 2 * Real.log ‖g j z‖
  have hp_sphere_le : ∀ z ∈ Metric.sphere (-α) ‖α‖, p z ≤ 1 := fun z hz ↦ by
    have hmem := hC_sphere z hz
    rw [mem_sphere_iff_norm, sub_neg_eq_add] at hz
    have hprod_le : ∏ j, ‖⟪v j, u_z z⟫_ℂ‖ ^ (t j ^ 2) ≤ ∏ j, ‖⟪v j, u⟫_ℂ‖ ^ (t j ^ 2) :=
      hmax hmem
    have hsplit_uz : ∏ j, ‖⟪v j, u_z z⟫_ℂ‖ ^ (t j ^ 2) =
        ‖α‖ ^ (t k ^ 2) * ∏ j ∈ Finset.univ.erase k, ‖⟪v j, u_z z⟫_ℂ‖ ^ (t j ^ 2) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖⟪v j, u_z z⟫_ℂ‖ ^ (t j ^ 2))
        (Finset.mem_univ k), hvk_uz, hz]
    have hsplit_u : ∏ j, ‖⟪v j, u⟫_ℂ‖ ^ (t j ^ 2) =
        ‖α‖ ^ (t k ^ 2) * ∏ j ∈ Finset.univ.erase k, ‖⟪v j, u⟫_ℂ‖ ^ (t j ^ 2) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ ‖⟪v j, u⟫_ℂ‖ ^ (t j ^ 2))
        (Finset.mem_univ k)).symm
    rw [hsplit_uz, hsplit_u] at hprod_le
    have herase_le := le_of_mul_le_mul_left hprod_le (Real.rpow_pos_of_pos hα_pos (t k ^ 2))
    have hden_pos : 0 < ∏ j ∈ Finset.univ.erase k, ‖⟪v j, u⟫_ℂ‖ ^ (t j ^ 2) :=
      Finset.prod_pos fun j _ ↦
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (hinner_ne j)) (t j ^ 2)
    calc p z = ∏ j ∈ Finset.univ.erase k, (‖⟪v j, u_z z⟫_ℂ‖ / ‖⟪v j, u⟫_ℂ‖) ^ (t j ^ 2) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [norm_div]
      _ = (∏ j ∈ Finset.univ.erase k, ‖⟪v j, u_z z⟫_ℂ‖ ^ (t j ^ 2)) /
            (∏ j ∈ Finset.univ.erase k, ‖⟪v j, u⟫_ℂ‖ ^ (t j ^ 2)) := by
          simp_rw [Real.div_rpow (norm_nonneg _) (norm_nonneg _), Finset.prod_div_distrib]
      _ ≤ 1 := (div_le_one hden_pos).mpr herase_le
  obtain ⟨z₀, hz₀_ball, hLz₀_pos, hs_gne⟩ :=
    exists_mem_ball_weighted_log_pos k (hv k) hinner_ne hlt hlag
  let J0 : Finset (Fin n) := (Finset.univ.erase k).filter fun j ↦ ⟪v j, v k⟫_ℂ ≠ 0
  let zeroPt : Fin n → ℂ := fun j ↦ -(⟪v j, u⟫_ℂ / ⟪v j, v k⟫_ℂ)
  let Z : Finset ℂ := J0.image zeroPt
  have hg_fac : ∀ j ∈ J0, ∀ z : ℂ, g j z = (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ) * (z - zeroPt j) := by
    intro j hj z
    have hvjk : ⟪v j, v k⟫_ℂ ≠ 0 := (Finset.mem_filter.mp hj).2
    simp only [g, u_z, inner_add_right, inner_smul_right, zeroPt]
    field_simp [hinner_ne j, hvjk]
    ring
  have hg_ne_of_notMem : ∀ z ∉ (Z : Set ℂ), ∀ j ∈ Finset.univ.erase k, g j z ≠ 0 := by
    intro z hz j hj
    by_cases hvjk : ⟪v j, v k⟫_ℂ = 0
    · simp [g, u_z, inner_add_right, inner_smul_right, hvjk, div_self (hinner_ne j)]
    · have hj0 : j ∈ J0 := Finset.mem_filter.mpr ⟨hj, hvjk⟩
      rw [hg_fac j hj0 z]
      refine mul_ne_zero (div_ne_zero hvjk (hinner_ne j)) (sub_ne_zero.mpr ?_)
      intro heq
      exact hz (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj0, heq.symm⟩))
  have hz₀_notMem : z₀ ∉ (Z : Set ℂ) := fun hz0 ↦ by
    obtain ⟨j, hj0, hj_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz0)
    have h0 : g j z₀ = 0 := by rw [hg_fac j hj0 z₀, hj_eq, sub_self, mul_zero]
    exact hs_gne j (Finset.mem_filter.mp hj0).1 h0
  have hp_cont : Continuous p := continuous_finsetProd _ fun j _ ↦
    (by fun_prop : Continuous fun z ↦ ‖g j z‖).rpow_const fun _ ↦ Or.inr (sq_nonneg (t j))
  have hp_zero_of_mem : ∀ w ∈ Z, p w = 0 := fun w hw ↦ by
    obtain ⟨j, hj0, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.prod_eq_zero (Finset.mem_filter.mp hj0).1 ?_
    have hgw : g j (zeroPt j) = 0 := by rw [hg_fac j hj0, sub_self, mul_zero]
    simp [hgw, (sq_pos_of_pos (ht_pos j)).ne']
  have hL_eq_log_p : ∀ z ∉ (Z : Set ℂ), 0 < p z ∧ L z = Real.log (p z) := fun z hz ↦ by
    have hgn : ∀ j ∈ Finset.univ.erase k, 0 < ‖g j z‖ := fun j hj ↦
      norm_pos_iff.mpr (hg_ne_of_notMem z hz j hj)
    have hp_pos : 0 < p z := Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos (hgn j hj) (t j ^ 2)
    have hlog : Real.log (p z) = L z := by
      dsimp only [p, L]
      rw [Real.log_prod fun j hj ↦ (Real.rpow_pos_of_pos (hgn j hj) (t j ^ 2)).ne']
      exact Finset.sum_congr rfl fun j hj ↦ Real.log_rpow (hgn j hj) (t j ^ 2)
    exact ⟨hp_pos, hlog.symm⟩
  obtain ⟨δ, hδ_pos, hδ_lt1, hδ_z0⟩ :=
    exists_radius_prod_lt_one_avoiding Z hp_cont hp_zero_of_mem hz₀_notMem
  let holes : Set ℂ := ⋃ w ∈ Z, Metric.ball w δ
  let K : Set ℂ := Metric.closedBall (-α) ‖α‖ \ holes
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (-α) ‖α‖).diff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hz₀K : z₀ ∈ K := ⟨Metric.ball_subset_closedBall hz₀_ball, fun hz ↦ by
    obtain ⟨w, hw, hwb⟩ := Set.mem_iUnion₂.mp hz
    exact hδ_z0 w hw hwb⟩
  have hK_compl : K ⊆ (Z : Set ℂ)ᶜ := fun z hz hzw ↦
    hz.2 (Set.mem_iUnion₂.mpr ⟨z, Finset.mem_coe.mp hzw, Metric.mem_ball_self hδ_pos⟩)
  have hL_cont : ContinuousOn L K := by
    refine continuousOn_finsetSum _ fun j hj ↦ ContinuousOn.mul continuousOn_const
      (ContinuousOn.log (by fun_prop) fun z hz ↦ ?_)
    exact norm_ne_zero_iff.mpr (hg_ne_of_notMem z (hK_compl hz) j hj)
  have hL_sub : Complex.IsLocSubMeanValue L (interior K) := by
    refine Complex.IsLocSubMeanValue.sum (Finset.univ.erase k) isOpen_interior ?_ fun j hj ↦ ?_
    · intro j hj
      have hg_eq : ∀ z : ℂ, g j z = (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ) * z + 1 := fun z ↦ by
        simp only [g, u_z, inner_add_right, inner_smul_right]
        rw [add_div, div_self (hinner_ne j)]
        ring
      simp_rw [hg_eq]
      exact isLocSubMeanValue_weight_log_affine (sq_nonneg (t j)) (⟪v j, v k⟫_ℂ / ⟪v j, u⟫_ℂ) 1
        isOpen_interior fun z hz ↦ by
          rw [← hg_eq z]
          exact hg_ne_of_notMem z (hK_compl (interior_subset hz)) j hj
    · refine ContinuousOn.mul continuousOn_const (ContinuousOn.log (by fun_prop) fun z hz ↦ ?_)
      exact norm_ne_zero_iff.mpr (hg_ne_of_notMem z (hK_compl (interior_subset hz)) j hj)
  obtain ⟨ζ, hζ_fr, hL_le⟩ :=
    Complex.exists_mem_frontier_le_of_isLocSubMeanValue hK_cpt hL_cont hL_sub z₀ hz₀K
  have hζ_K : ζ ∈ K := hK_cpt.isClosed.frontier_subset hζ_fr
  have hζ_loc := mem_sphere_or_closedBall_of_frontier_diff_holes α Z δ hζ_fr hζ_K
  obtain ⟨hp_pos, hL_eq⟩ := hL_eq_log_p ζ (hK_compl hζ_K)
  have hLζ_le : L ζ ≤ 0 := by
    rw [hL_eq]
    rcases hζ_loc with hsp | ⟨w, hw, hcb⟩
    · exact Real.log_nonpos hp_pos.le (hp_sphere_le ζ hsp)
    · exact Real.log_nonpos hp_pos.le (hδ_lt1 w hw ζ hcb).le
  linarith

end SubharmonicWeightedMaximizer

/-! ### 2. Sphere compactness and equal-weight complex plank theorem -/

section CompactnessAndEqualWeight

/-- In any nontrivial finite-dimensional complex inner product space `H`, the weighted inner-product
modulus product `x ↦ ∏ k, ‖⟪v k, x⟫_ℂ‖ ^ w k` (`0 ≤ w k`) attains a maximum on the unit sphere
`Metric.sphere (0 : H) 1`. -/
theorem InnerProductSpace.exists_isMaxOn_prod_norm_inner_rpow_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H]
    {n : ℕ} (v : Fin n → H) {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∃ u ∈ Metric.sphere (0 : H) 1,
      IsMaxOn (fun x : H ↦ ∏ k, ‖⟪v k, x⟫_ℂ‖ ^ w k) (Metric.sphere (0 : H) 1) u := by
  have : ProperSpace H := FiniteDimensional.proper ℂ H
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hnx₀ : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let u₀ : H := ((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀
  have hu₀_mem : u₀ ∈ Metric.sphere (0 : H) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hnx₀.le), inv_mul_cancel₀ hnx₀.ne']
  have hf_cont : Continuous (fun x : H ↦ ∏ k, ‖⟪v k, x⟫_ℂ‖ ^ w k) :=
    continuous_finsetProd _ fun k _ ↦
      (continuous_const.inner continuous_id).norm.rpow_const fun _ ↦ Or.inr (hw k)
  exact (isCompact_sphere (0 : H) 1).exists_isMaxOn ⟨u₀, hu₀_mem⟩ hf_cont.continuousOn

/-- Equal-weight compactness maximizer lemma (`line 66` of `main.tex`): in any nontrivial
finite-dimensional complex inner product space `H`, `x ↦ ∏ k, ‖⟪v k, x⟫_ℂ‖` attains a maximum on
`Metric.sphere (0 : H) 1`. -/
theorem InnerProductSpace.exists_isMaxOn_prod_norm_inner_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H]
    {n : ℕ} (v : Fin n → H) :
    ∃ u ∈ Metric.sphere (0 : H) 1,
      IsMaxOn (fun x : H ↦ ∏ k, ‖⟪v k, x⟫_ℂ‖) (Metric.sphere (0 : H) 1) u := by
  simpa [Real.rpow_one] using
    InnerProductSpace.exists_isMaxOn_prod_norm_inner_rpow_of_finiteDimensional v (w := fun _ ↦ 1)
      fun _ ↦ zero_le_one

/-- **Equal-weight Complex Plank Theorem (via Ortega-Moreno's maximizer proof)**: for any `0 < n`
unit vectors `v : Fin n → H` in an arbitrary complex inner product space `H`, there exists a unit
vector `u : H` with `1 / √n ≤ ‖⟪v k, u⟫_ℂ‖` for every `k`. -/
theorem InnerProductSpace.exists_unit_norm_forall_inv_sqrt_le_norm_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} (hn : 0 < n) (v : Fin n → H)
    (hv : ∀ k, ‖v k‖ = 1) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ k, 1 / Real.sqrt n ≤ ‖⟪v k, u⟫_ℂ‖ := by
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let vS : Fin n → S := fun k ↦ ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩
  have hvS : ∀ k, ‖vS k‖ = 1 := fun k ↦ hv k
  have : Nontrivial S := ⟨⟨vS ⟨0, hn⟩, 0, fun h0 ↦ by simpa [h0] using hvS ⟨0, hn⟩⟩⟩
  obtain ⟨u, hu_mem, hu_max⟩ :=
    InnerProductSpace.exists_isMaxOn_prod_norm_inner_of_finiteDimensional vS
  have hge :=
    InnerProductSpace.inv_sqrt_le_norm_inner_of_isMaxOn_prod_norm_inner hvS hu_mem hu_max
  refine ⟨u, ?_, fun k ↦ ?_⟩
  · exact mem_sphere_zero_iff_norm.mp hu_mem
  · simpa [vS, Submodule.coe_inner] using hge k

end CompactnessAndEqualWeight

/-! ### 3. Ball's complex plank theorem, covering form, and optimality -/

section ComplexPlankTheorem

/-- **Keith Ball's Complex Plank Theorem (via Ortega-Moreno's proof)**: for any unit vectors
`v : Fin n → H` in an arbitrary complex inner product space `H` and nonnegative reals
`t : Fin n → ℝ` with `∑ k, t k ^ 2 = 1`, there exists a unit vector `u : H` satisfying
`t k ≤ ‖⟪v k, u⟫_ℂ‖` for every `k`. -/
theorem InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} (v : Fin n → H)
    (hv : ∀ k, ‖v k‖ = 1) (t : Fin n → ℝ) (ht : ∀ k, 0 ≤ t k)
    (ht_sum : ∑ k, t k ^ 2 = 1) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ k, t k ≤ ‖⟪v k, u⟫_ℂ‖ := by
  classical
  let PosIdx := {k : Fin n // 0 < t k}
  let m : ℕ := Fintype.card PosIdx
  let e : Fin m ≃ PosIdx := (Fintype.equivFin PosIdx).symm
  let v' : Fin m → H := fun i ↦ v (e i).1
  let t' : Fin m → ℝ := fun i ↦ t (e i).1
  have hv' : ∀ i, ‖v' i‖ = 1 := fun i ↦ hv (e i).1
  have ht'_pos : ∀ i, 0 < t' i := fun i ↦ (e i).2
  have ht'_sum : ∑ i, t' i ^ 2 = 1 := by
    calc ∑ i, t' i ^ 2 = ∑ x : PosIdx, t x.1 ^ 2 := e.sum_comp fun x ↦ t x.1 ^ 2
      _ = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < t k), t k ^ 2 :=
          (Finset.sum_subtype (Finset.univ.filter fun k : Fin n ↦ 0 < t k)
            (fun _ ↦ by simp) (fun k ↦ t k ^ 2)).symm
      _ = ∑ k, t k ^ 2 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
          have hk0 : t k = 0 := le_antisymm (not_lt.mp (by simpa using hk)) (ht k)
          simp [hk0]
      _ = 1 := ht_sum
  have hpos_ne : Nonempty PosIdx := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have ht0 : ∀ k, t k = 0 := fun k ↦ by
      by_contra hne
      exact hemp.false ⟨k, lt_of_le_of_ne (ht k) (Ne.symm hne)⟩
    have h0 : ∑ k, t k ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [ht0 k]
    linarith [ht_sum, h0]
  have hm_pos : 0 < m := Fintype.card_pos
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range v')
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v')
  let vS : Fin m → S := fun i ↦ ⟨v' i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hvS : ∀ i, ‖vS i‖ = 1 := fun i ↦ hv' i
  have : Nontrivial S := ⟨⟨vS ⟨0, hm_pos⟩, 0, fun h0 ↦ by
    have h1 := hvS ⟨0, hm_pos⟩; rw [h0, norm_zero] at h1; exact zero_ne_one h1⟩⟩
  obtain ⟨u, hu_mem, hu_max⟩ :=
    InnerProductSpace.exists_isMaxOn_prod_norm_inner_rpow_of_finiteDimensional vS
      (fun i ↦ sq_nonneg (t' i))
  have hge :=
    InnerProductSpace.le_norm_inner_of_isMaxOn_prod_norm_inner_rpow hvS ht'_pos ht'_sum hu_mem
      hu_max
  refine ⟨u, ?_, fun k ↦ ?_⟩
  · exact mem_sphere_zero_iff_norm.mp hu_mem
  · by_cases htk : 0 < t k
    · let i : Fin m := e.symm ⟨k, htk⟩
      have heq : v (e i).1 = v k := by simp [i]
      have hteq : t (e i).1 = t k := by simp [i]
      have hi := hge i
      simpa [vS, v', t', Submodule.coe_inner, heq, hteq] using hi
    · have hk0 : t k = 0 := le_antisymm (not_lt.mp htk) (ht k)
      rw [hk0]
      exact norm_nonneg _

/-- **Ball's Complex Plank Theorem in $\mathbb{C}^d$ (`Abstract`, line 39 of `main.tex`)**:
if `v₁, ..., vₙ` are unit vectors in `EuclideanSpace ℂ (Fin d)` and `t₁, ..., tₙ ≥ 0` satisfy
`∑ k, t k ^ 2 = 1`, then there exists a unit vector `u` in `EuclideanSpace ℂ (Fin d)` with
`t k ≤ ‖⟪v k, u⟫_ℂ‖` for every `k`. -/
theorem EuclideanSpace.exists_unit_norm_forall_le_norm_inner_complex {d n : ℕ}
    (v : Fin n → EuclideanSpace ℂ (Fin d)) (hv : ∀ k, ‖v k‖ = 1) (t : Fin n → ℝ)
    (ht : ∀ k, 0 ≤ t k) (ht_sum : ∑ k, t k ^ 2 = 1) :
    ∃ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 ∧ ∀ k, t k ≤ ‖⟪v k, u⟫_ℂ‖ :=
  InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_eq_one v hv t ht ht_sum

/-- Subunit-sum generalization of Ball's complex plank theorem in a nontrivial complex inner
product space `H` (`∑ k, t k ^ 2 ≤ 1`). -/
theorem InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {n : ℕ} (v : Fin n → H)
    (hv : ∀ k, ‖v k‖ = 1) (t : Fin n → ℝ) (ht : ∀ k, 0 ≤ t k)
    (ht_sum : ∑ k, t k ^ 2 ≤ 1) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ k, t k ≤ ‖⟪v k, u⟫_ℂ‖ := by
  let S : ℝ := ∑ k, t k ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ sq_nonneg (t k)
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have ht0 : ∀ k, t k = 0 := fun k ↦ by
      have hk0 : t k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (t j)).mp hS0.symm k
          (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hk0
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, fun k ↦ by rw [ht0 k]; exact norm_nonneg _⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
      inv_mul_cancel₀ hnx.ne']
  · let r : ℝ := Real.sqrt S
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hS_pos
    have hr_le1 : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa [S] using ht_sum⟩
    let t' : Fin n → ℝ := fun k ↦ t k / r
    have ht'_nn : ∀ k, 0 ≤ t' k := fun k ↦ div_nonneg (ht k) hr_pos.le
    have ht'_sum : ∑ k, t' k ^ 2 = 1 := by
      simp only [t', r, div_pow, ← Finset.sum_div, Real.sq_sqrt hS_nn, S]
      exact div_self hS_pos.ne'
    obtain ⟨u, hu_norm, hu_ge⟩ :=
      InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_eq_one v hv t' ht'_nn
        ht'_sum
    refine ⟨u, hu_norm, fun k ↦ ?_⟩
    calc t k = r * (t k / r) := (mul_div_cancel₀ (t k) hr_pos.ne').symm
      _ ≤ 1 * ‖⟪v k, u⟫_ℂ‖ := mul_le_mul hr_le1 (hu_ge k) (div_nonneg (ht k) hr_pos.le)
          zero_le_one
      _ = ‖⟪v k, u⟫_ℂ‖ := one_mul _

/-- Strict complex plank theorem when `∑ k, t k ^ 2 < 1` in a nontrivial complex inner product
space `H`. -/
theorem InnerProductSpace.exists_unit_norm_forall_lt_norm_inner_of_sum_sq_lt_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {n : ℕ} (v : Fin n → H)
    (hv : ∀ k, ‖v k‖ = 1) (t : Fin n → ℝ) (ht : ∀ k, 0 ≤ t k)
    (ht_lt : ∑ k, t k ^ 2 < 1) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ k, t k < ‖⟪v k, u⟫_ℂ‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, fun k ↦ Fin.elim0 k⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
      inv_mul_cancel₀ hnx.ne']
  · let ε : ℝ := 1 - ∑ k, t k ^ 2
    have hε : 0 < ε := sub_pos.mpr ht_lt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let s : Fin n → ℝ := fun k ↦ Real.sqrt (t k ^ 2 + ε / n)
    have hs_gt : ∀ k, t k < s k := fun k ↦ by
      rw [← Real.sqrt_sq (ht k)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (div_pos hε hn_pos))
    have hs_sum : ∑ k, s k ^ 2 = 1 := by
      have hsq : ∀ k, s k ^ 2 = t k ^ 2 + ε / n := fun k ↦
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_pos hε hn_pos).le)
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hn_pos.ne']
      dsimp only [ε]
      ring
    obtain ⟨u, hu_norm, hu_ge⟩ :=
      InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_eq_one v hv s
        (fun _ ↦ Real.sqrt_nonneg _) hs_sum
    exact ⟨u, hu_norm, fun k ↦ (hs_gt k).trans_le (hu_ge k)⟩

/-- Covering form of Ball's complex plank theorem via Ortega-Moreno's proof (`line 55` of
`main.tex`): if finitely many origin-symmetric complex planks `{z | ‖⟪v k, z⟫_ℂ‖ ≤ t k}`
(`‖v k‖ = 1`, `0 ≤ t k`) cover `Metric.closedBall (0 : H) 1`, then `1 ≤ ∑ k, t k ^ 2`. -/
theorem InnerProductSpace.one_le_sum_sq_of_closedCovers_closedBall_via_max {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} (v : Fin n → H)
    (hv : ∀ k, ‖v k‖ = 1) (t : Fin n → ℝ) (ht : ∀ k, 0 ≤ t k)
    (hcov : Metric.closedBall (0 : H) 1 ⊆ ⋃ k, {z : H | ‖⟪v k, z⟫_ℂ‖ ≤ t k}) :
    1 ≤ ∑ k, t k ^ 2 := by
  by_cases hnt : Nontrivial H
  · by_contra hlt
    push Not at hlt
    obtain ⟨u, hu_norm, hu_gt⟩ :=
      InnerProductSpace.exists_unit_norm_forall_lt_norm_inner_of_sum_sq_lt_one v hv t ht hlt
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov (mem_closedBall_zero_iff.mpr hu_norm.le))
    exact not_le_of_gt (hu_gt k) hk
  · rw [not_nontrivial_iff_subsingleton] at hnt
    obtain ⟨k, _⟩ := Set.mem_iUnion.mp (hcov (Metric.mem_closedBall_self zero_le_one))
    have hvk0 : v k = 0 := Subsingleton.elim _ _
    have hv1 := hv k
    rw [hvk0, norm_zero] at hv1
    exact absurd hv1 zero_ne_one

/-- Complex Hilbert-space covering form with unnormalized continuous linear functionals (`line 55`
of `main.tex`): if `{z | ‖φ k z‖ ≤ w k}` (`φ k ≠ 0`, `0 ≤ w k`) cover `Metric.closedBall (0 : H) 1`
in a complex Hilbert space `H`, then `1 ≤ ∑ k, (w k / ‖φ k‖) ^ 2`. -/
theorem InnerProductSpace.one_le_sum_sq_div_norm_of_closedCovers_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (φ : Fin n → StrongDual ℂ H) (hφ : ∀ k, φ k ≠ 0) (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hcov : Metric.closedBall (0 : H) 1 ⊆ ⋃ k, {z : H | ‖φ k z‖ ≤ w k}) :
    1 ≤ ∑ k, (w k / ‖φ k‖) ^ 2 := by
  let y : Fin n → H := fun k ↦ (_root_.InnerProductSpace.toDual ℂ H).symm (φ k)
  have hy_norm : ∀ k, ‖y k‖ = ‖φ k‖ := fun k ↦ by
    simp [y]
  have hy_pos : ∀ k, 0 < ‖y k‖ := fun k ↦ by
    rw [hy_norm k]
    exact norm_pos_iff.mpr (hφ k)
  let v : Fin n → H := fun k ↦ ((‖y k‖⁻¹ : ℝ) : ℂ) • y k
  have hv : ∀ k, ‖v k‖ = 1 := fun k ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hy_pos k).le),
      inv_mul_cancel₀ (hy_pos k).ne']
  refine InnerProductSpace.one_le_sum_sq_of_closedCovers_closedBall_via_max v hv
    (fun k ↦ w k / ‖φ k‖) (fun k ↦ div_nonneg (hw k) (norm_nonneg _)) fun z hz ↦ ?_
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hz)
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  have hinner : ‖⟪v k, z⟫_ℂ‖ = ‖φ k z‖ / ‖φ k‖ := by
    rw [show ⟪v k, z⟫_ℂ = ((‖y k‖⁻¹ : ℝ) : ℂ) * ⟪y k, z⟫_ℂ by
        simp [v, inner_smul_left], norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (hy_pos k).le),
      _root_.InnerProductSpace.toDual_symm_apply, hy_norm k, inv_mul_eq_div]
  rw [Set.mem_ofPred_eq, hinner]
  rw [Set.mem_ofPred_eq] at hk
  exact div_le_div_of_nonneg_right hk (norm_nonneg _)

/-- **Optimality of the complex plank threshold (`line 55` of `main.tex`)**: for any nonnegative
`t : Fin d → ℝ` with `∑ k, t k ^ 2 = 1`, the orthonormal origin-symmetric complex planks
`{z | ‖⟪basisFun k, z⟫_ℂ‖ ≤ t k}` cover the closed unit ball of `EuclideanSpace ℂ (Fin d)` while
achieving `∑ k, t k ^ 2 = 1`. -/
theorem EuclideanSpace.closedCovers_closedBall_orthonormal_complex {d : ℕ} (t : Fin d → ℝ)
    (ht : ∀ k, 0 ≤ t k) (ht_sum : ∑ k, t k ^ 2 = 1) :
    Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) 1 ⊆
        ⋃ k, {z : EuclideanSpace ℂ (Fin d) |
          ‖⟪_root_.EuclideanSpace.basisFun (Fin d) ℂ k, z⟫_ℂ‖ ≤ t k} ∧
      ∑ k, t k ^ 2 = 1 := by
  refine ⟨fun z hz ↦ ?_, ht_sum⟩
  by_contra hnot
  have hlt : ∀ k, t k < ‖⟪_root_.EuclideanSpace.basisFun (Fin d) ℂ k, z⟫_ℂ‖ := fun k ↦ by
    by_contra hle
    exact hnot (Set.mem_iUnion.mpr ⟨k, not_lt.mp hle⟩)
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0 : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst h0
    simp at ht_sum
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hsum_lt : ∑ k, t k ^ 2 < ∑ k, ‖⟪_root_.EuclideanSpace.basisFun (Fin d) ℂ k, z⟫_ℂ‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
      pow_lt_pow_left₀ (hlt k) (ht k) two_ne_zero
  have hz_sq : ∑ k, ‖⟪_root_.EuclideanSpace.basisFun (Fin d) ℂ k, z⟫_ℂ‖ ^ 2 = ‖z‖ ^ 2 := by
    simp_rw [_root_.EuclideanSpace.basisFun_inner, ← _root_.EuclideanSpace.norm_sq_eq]
  have hz1 : ‖z‖ ^ 2 ≤ 1 := by
    have h1 := mem_closedBall_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  linarith

/-- **Negative sharpness of Ball's complex plank theorem (`line 55`)**: whenever `1 < ∑ k, t k ^ 2`
(`0 ≤ t k`), no `u ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) 1` satisfies
`t k ≤ ‖⟪basisFun k, u⟫_ℂ‖` for all `k`. -/
theorem EuclideanSpace.not_exists_unit_norm_orthonormal_gt_one {d : ℕ} (t : Fin d → ℝ)
    (ht : ∀ k, 0 ≤ t k) (hgt : 1 < ∑ k, t k ^ 2) :
    ¬ ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) 1,
        ∀ k, t k ≤ ‖⟪_root_.EuclideanSpace.basisFun (Fin d) ℂ k, u⟫_ℂ‖ := by
  rintro ⟨u, hu, hge⟩
  have hsum_le : ∑ k : Fin d, t k ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [_root_.EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := hge k
    rw [_root_.EuclideanSpace.basisFun_inner] at hk
    exact pow_le_pow_left₀ (ht k) hk 2
  have hu1 : ‖u‖ ^ 2 ≤ 1 := by
    have h := mem_closedBall_zero_iff.mp hu
    nlinarith [norm_nonneg u]
  linarith

end ComplexPlankTheorem

/-! ### 4. Joint non-vacuity witnesses on $\mathbb{C}^2$ and $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section Witnesses

/-- Joint non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` with non-orthogonal unit vectors having
nontrivial imaginary entries (`⟪v₀, v₁⟫_ℂ ≠ 0`) and mixed positive/zero weights `(3/5, 4/5, 0)`
satisfying `∑ k, t k ^ 2 = 1`. -/
theorem InnerProductSpace.exists_complexPlank_nonOrthogonal_finThree :
    let v : Fin 3 → EuclideanSpace ℂ (Fin 2) := fun k ↦
      if k = 0 then WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else 0)
      else if k = 1 then
        WithLp.toLp 2 (fun j : Fin 2 ↦
          if j = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
      else WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ) * Complex.I)
    let t : Fin 3 → ℝ := fun k ↦ if k = 0 then 3 / 5 else if k = 1 then 4 / 5 else 0
    (∀ k, ‖v k‖ = 1) ∧ ⟪v 0, v 1⟫_ℂ ≠ 0 ∧ (∀ k, 0 ≤ t k) ∧ t 2 = 0 ∧ ∑ k, t k ^ 2 = 1 ∧
      ∃ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 ∧ ∀ k, t k ≤ ‖⟪v k, u⟫_ℂ‖ := by
  intro v t
  have hv : ∀ k, ‖v k‖ = 1 := fun k ↦ by
    fin_cases k
    · have hsq : ‖v 0‖ ^ 2 = 1 := by
        rw [_root_.EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v 0)])
    · have hsq : ‖v 1‖ ^ 2 = 1 := by
        rw [_root_.EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 +
          ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt zero_le_two]
        norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v 1)])
    · have hsq : ‖v 2‖ ^ 2 = 1 := by
        rw [_root_.EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖(3 / 5 : ℂ)‖ ^ 2 + ‖(4 / 5 : ℂ) * Complex.I‖ ^ 2 = 1
        rw [norm_mul, Complex.norm_I, mul_one]
        norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v 2)])
  have hnonorth : ⟪v 0, v 1⟫_ℂ ≠ 0 := by
    have heq : ⟪v 0, v 1⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [_root_.EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [v]
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have ht_nn : ∀ k : Fin 3, 0 ≤ t k := fun k ↦ by fin_cases k <;> norm_num [t]
  have ht_sum : ∑ k : Fin 3, t k ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [t]
  exact ⟨hv, hnonorth, ht_nn, rfl, ht_sum,
    InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_eq_one v hv t ht_nn ht_sum⟩

private lemma evalCLM_complex_l2_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i x = x i := rfl

private lemma norm_evalCLM_complex_l2 (i : ℕ) :
    ‖lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i‖ = 1 := by
  have hle : ‖lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [evalCLM_complex_l2_apply] using lp.norm_apply_le_norm (p := 2) (by norm_num) x i
  have hge : 1 ≤ ‖lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i‖ := by
    have h := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i).le_opNorm (lp.single 2 i (1 : ℂ))
    simpa [evalCLM_complex_l2_apply, lp.norm_single] using h
  exact le_antisymm hle hge

/-- Infinite-dimensional joint non-vacuity witness on `ℓ²(ℕ, ℂ)` for
`InnerProductSpace.one_le_sum_sq_div_norm_of_closedCovers_closedBall`: distinct coordinate
functionals `φ₀ = 2 e₀`, `φ₁ = 3 e₁` with non-unit norms and weights `w = (6/5, 12/5)` cover
`Metric.closedBall 0 1` with `∑ k, (w k / ‖φ k‖) ^ 2 = 1`. -/
theorem InnerProductSpace.exists_complexPlank_closedCovers_l2 :
    ∃ (φ : Fin 2 → StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (w : Fin 2 → ℝ),
      (∀ k, φ k ≠ 0) ∧ (∀ k, 0 ≤ w k) ∧ (∀ k, ‖φ k‖ ≠ 1) ∧
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 ⊆ ⋃ k, {z | ‖φ k z‖ ≤ w k} ∧
      (1 : ℝ) ≤ ∑ k, (w k / ‖φ k‖) ^ 2 ∧ ∑ k, (w k / ‖φ k‖) ^ 2 = 1 := by
  let φ : Fin 2 → StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun k ↦
    if k = 0 then (2 : ℂ) • lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0
    else (3 : ℂ) • lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1
  let w : Fin 2 → ℝ := fun k ↦ if k = 0 then 6 / 5 else 12 / 5
  have hnorm0 : ‖φ 0‖ = 2 := by simp [φ, norm_smul, norm_evalCLM_complex_l2]
  have hnorm1 : ‖φ 1‖ = 3 := by simp [φ, norm_smul, norm_evalCLM_complex_l2]
  have hφ_ne : ∀ k : Fin 2, φ k ≠ 0 :=
    Fin.forall_fin_two.mpr ⟨fun h ↦ by simp [h] at hnorm0, fun h ↦ by simp [h] at hnorm1⟩
  have hw_nn : ∀ k : Fin 2, 0 ≤ w k :=
    Fin.forall_fin_two.mpr ⟨by norm_num [w], by norm_num [w]⟩
  have hφ_ne1 : ∀ k : Fin 2, ‖φ k‖ ≠ 1 :=
    Fin.forall_fin_two.mpr ⟨by rw [hnorm0]; norm_num, by rw [hnorm1]; norm_num⟩
  have hcov : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 ⊆ ⋃ k, {z | ‖φ k z‖ ≤ w k} := by
    intro z hz
    by_contra hnot
    have hsum_le : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      have hsumm : Summable (fun i : ℕ ↦ ‖z i‖ ^ (2 : ℝ)) := by
        have h := (lp.memℓp z).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simpa using h
      have htsum : ‖z‖ ^ (2 : ℝ) = ∑' i : ℕ, ‖z i‖ ^ (2 : ℝ) := by
        have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) z
        simpa using h
      have hfin := hsumm.sum_le_tsum ({0, 1} : Finset ℕ) fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
      rw [Finset.sum_pair (by decide), ← htsum] at hfin
      simpa only [Real.rpow_two] using hfin
    have hz1 : ‖z‖ ^ 2 ≤ 1 := by
      have h := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    have hgt0 : 3 / 5 < ‖z 0‖ := by
      have hn0 : ¬ ‖φ 0 z‖ ≤ w 0 := fun hk ↦ hnot (Set.mem_iUnion.mpr ⟨0, hk⟩)
      simp only [φ, w, ite_true, smul_apply, smul_eq_mul,
        evalCLM_complex_l2_apply, norm_mul, Complex.norm_ofNat] at hn0
      linarith [not_le.mp hn0]
    have hgt1 : 4 / 5 < ‖z 1‖ := by
      have hn1 : ¬ ‖φ 1 z‖ ≤ w 1 := fun hk ↦ hnot (Set.mem_iUnion.mpr ⟨1, hk⟩)
      simp only [φ, w, Fin.isValue, one_ne_zero, ite_false, smul_apply,
        smul_eq_mul, evalCLM_complex_l2_apply, norm_mul, Complex.norm_ofNat] at hn1
      linarith [not_le.mp hn1]
    have hsq0 : (3 / 5 : ℝ) ^ 2 < ‖z 0‖ ^ 2 := by nlinarith
    have hsq1 : (4 / 5 : ℝ) ^ 2 < ‖z 1‖ ^ 2 := by nlinarith
    linarith
  have hge1 : 1 ≤ ∑ k, (w k / ‖φ k‖) ^ 2 :=
    InnerProductSpace.one_le_sum_sq_div_norm_of_closedCovers_closedBall φ hφ_ne w hw_nn hcov
  have heq1 : ∑ k, (w k / ‖φ k‖) ^ 2 = 1 := by
    rw [Fin.sum_univ_two, hnorm0, hnorm1]
    norm_num [w]
  exact ⟨φ, w, hφ_ne, hw_nn, hφ_ne1, hcov, hge1, heq1⟩

end Witnesses

end Papers.arxiv_2111_03961
